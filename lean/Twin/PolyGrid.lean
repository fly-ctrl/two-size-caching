import Twin.PolyUniform

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

/-- Row zero is a lower bound on total profit, the remaining rows
    use an upper bound on loads. -/
structure Grid (D : Type) where
  legal : D → Prop
  width : D → ℕ
  slots : D → ℕ
  cap : D → ℕ
  target : D → ℕ
  profit : D → ℕ → ℕ
  load : D → ℕ → ℕ → Bool → ℕ

namespace Grid
variable (G : Grid D) (x : D)

def yes := G.legal x ∧ ∃ p : Fin (G.width x) → Bool,
  G.target x ≤ (∑ i, if p i then G.profit x i.val else 0) ∧
  ∀ t : Fin (G.slots x), (∑ i, G.load x t.val i.val (p i)) ≤ G.cap x
def term (t i : ℕ) (b : Bool) :=
  if t=0 then if b then G.profit x i else 0 else G.load x (t-1) i b
def finish (t z : ℕ) := (t=0 → G.target x≤z) ∧ (t≠0 → z≤G.cap x)

def test (p : Fin (G.width x) → Bool) (t : ℕ) :=
  G.finish x t (∑ i, G.term x t i.val (p i))

theorem yes_iff : G.yes x ↔ G.legal x ∧ ∃ p,
    ∀ t : Fin (G.slots x+1), G.test x p t.val := by
  apply and_congr_right
  intro _
  apply exists_congr
  intro p
  simp [Fin.forall_fin_succ,test,finish,term]

def bound := 1+∑ t : Fin (G.slots x+1), ∑ i : Fin (G.width x),
  (G.term x t.val i.val true + G.term x t.val i.val false)
def stride := G.width x+1
def count := (G.slots x+1)*G.stride x
def top (t i : ℕ) := G.width x + (i + G.stride x*t)
def locations (t i : ℕ) (j : Fin 3) :=
  if j=0 then i else if j=1 then G.top x t i else G.top x t i+1
def query (t i : ℕ) (v : Fin 3 → ℕ) :=
  G.legal x ∧ (i=0 → v 1=0) ∧
    (i<G.width x → v 2 = v 1 + G.term x t i (decide (v 0=1))) ∧
    (i=G.width x → G.finish x t (v 1))
def checker (G : Grid D) : Check D 3 :=
  ⟨G.count,G.bound,
    fun x r => G.locations x (r/G.stride x) (r%G.stride x),
    fun x r => G.query x (r/G.stride x) (r%G.stride x)⟩

theorem step (t i : ℕ) : G.top x t (i+1)=G.top x t i+1 := by unfold top; omega
theorem pos : 0<G.stride x := Nat.succ_pos _
theorem loc_eq (t i : ℕ) : G.locations x t i 0=i ∧
    G.locations x t i 1=G.top x t i ∧ G.locations x t i 2=G.top x t (i+1) :=
  ⟨rfl,rfl,(G.step x t i).symm⟩

theorem good (w : ℕ → ℕ) :
    G.checker.good x w ↔ (∀ i, w i≤G.bound x) ∧ ∀ t : Fin (G.slots x+1),
      ∀ i : Fin (G.stride x), G.query x t.val i.val (w ∘ G.locations x t.val i.val) := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h t i
    have e : i.val+G.stride x*t.val<G.count x := by
      have m := Nat.mul_le_mul_left (G.stride x) t.isLt
      rw [Nat.mul_succ,Nat.mul_comm _ (G.slots x+1)] at m
      unfold count
      omega
    have v := h ⟨_,e⟩
    simp only [checker,Nat.add_mul_div_left _ _ (G.pos x),Nat.div_eq_of_lt i.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt] at v
    exact v
  intro h i
  exact h ⟨_,(Nat.div_lt_iff_lt_mul (G.pos x)).mpr i.isLt⟩ ⟨_,Nat.mod_lt i.val (G.pos x)⟩

end Grid

end
end Twin.Poly

