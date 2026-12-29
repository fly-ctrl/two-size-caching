import Twin.PolySymbol

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

def width (x : Data) (T : ℕ) := x.length+T+1
def cellAddr (N t i : ℕ) := i+(N+5)*t
def readAt (N t i : ℕ) (j : Fin 9) :=
  if j=0 then cellAddr N t 0 else
  if j=1 then cellAddr N t 1 else
  if j=2 then cellAddr N t (i+5) else
  if j=3 then cellAddr N t 2 else
  if j=4 then cellAddr N t 3 else
  if j=5 then cellAddr N t 4 else
  if j=6 then cellAddr N (t+1) 0 else
  if j=7 then cellAddr N (t+1) 1 else cellAddr N (t+1) (i+5)

def localTest (M : Machine) (x : Data) (T t i : ℕ) (v : Fin 9 → ℕ) :=
  (t=0 → v 0=M.start ∧ v 1=0 ∧ v 2=initial x i) ∧
  (t=T → v 0 ∈ M.final) ∧
  (t<T → (i=v 1 → v 2=v 3) ∧ M.permit (v 0) (v 3) (v 6) (v 4) (v 5) ∧
    v 7=move (v 1) (v 5) ∧ v 8=if i=v 1 then v 4 else v 2)

def query (M : Machine) (x : Data) (T : ℕ) (w : ℕ → ℕ) :=
  ∀ t, t≤T → ∀ i, i<width x T →
    localTest M x T t i (w ∘ readAt (width x T) t i)

def within (d : ℕ) (x : Data) := (x.length+2)^d

def tableau (M : Machine) (d : ℕ) : Check Data 9 where
  rows x := (within d x+1)*width x (within d x)
  bound x := M.limit+within d x
  addr x k :=
    let N := width x (within d x)
    readAt N (k/N) (k%N)
  ok x k :=
    let N := width x (within d x)
    localTest M x (within d x) (k/N) (k%N)

theorem wide (x : Data) (T : ℕ) : T<width x T := by unfold width; omega
theorem pos (x : Data) (T : ℕ) : 0<width x T := Nat.succ_pos _

theorem flatten (M : Machine) (d : ℕ) (x : Data) (w : ℕ → ℕ) :
    (tableau M d).good x w ↔ (∀ i, w i≤M.limit+within d x) ∧
      query M x (within d x) w := by
  refine and_congr_right fun _ => ?_
  let T := within d x
  let N := width x T
  constructor
  · intro h t a i b
    change i<N at b
    have e : i+N*t<(T+1)*N := by
      have g := Nat.mul_le_mul_left N (Nat.succ_le_succ a)
      rw [Nat.mul_succ,Nat.mul_comm _ (within d x+1)] at g
      unfold T
      omega
    have m := h ⟨_,e⟩
    change localTest M x T ((i+N*t)/N) ((i+N*t)%N)
      (w ∘ readAt N ((i+N*t)/N) ((i+N*t)%N)) at m
    have u : 0<N := pos _ _
    rw [Nat.add_mul_div_left _ _ u,Nat.div_eq_of_lt b,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b] at m
    exact m
  intro h i
  exact h (i.val/N) (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (pos _ _)).mpr i.isLt)) _ (Nat.mod_lt i.val (pos _ _))

end TM

end
end Twin.Poly

