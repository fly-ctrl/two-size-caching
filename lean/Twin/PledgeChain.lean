import Twin.PledgeClause

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {v : ℕ} {x : Bits v} {p j : Fin 3}
    {z σ : Bool} {e : Triple v} {V : Panel v} {k : ℕ}

def close (s : Spec) (v : ℕ) : Plan (Capsule.tail s v) :=
  seq (layer s true false (wide _) (Capsule.stop s v))
      (layer s false false (final v) (Capsule.stop s v))

variable {A : Block s (Cols v)}
def run (x : Bits v) (a : Plan A) (σ : Bool) :
    ∀ es, Plan (line s σ es A)
  | [] => a
  | e::es => seq (check s σ x e) (run x a σ es)

def lead (s : Spec) (v : ℕ) : Plan (head s v) :=
  layer s false false (first v) (start s v)

def write (s : Spec) (F : Formula v) (x : Bits v) : Plan (circuit s F) :=
  seq (lead s v) (run x (run x (close s v) true F.pos) false F.neg)

def Safe (x : Bits v) (a : Plan A) (k : ℕ) :=
  ∀ (y : Bits v), (∀ i,x i=true → y i=true) → ∀ q,
    Good a (capacity s v) (grid s y q) (Capsule.stop s v) k

theorem close_good (s : Spec) (x : Bits v) : Safe x (close s v) 0 := by
  intro y _ q
  have b : banded s (capacity s v) (Capsule.stop s v) := grid_ok _ _ _
  have m : Capsule.advance false (grid s y q) (Capsule.stop s v) :=
    shift s (fun _ e => (Bool.false_ne_true e).elim) (.inr rfl)
  exact (spread b m true).join (prepare (fun _ => le_rfl) b (.refl _) false)

theorem run_good {a : Plan A} (g : Safe x a k) (σ : Bool) (es : List (Triple v)) :
    Safe x (run x a σ es) (losses σ x es+k) := by
  induction es with
  | nil =>
    rw [show losses σ x []=0 by rfl,zero_add]
    exact g
  | cons e es ih =>
    intro y h q
    have l := check_good (s:=s) (V:=grid s y q) (x:=x)
      (fun _ => shift s h (.inl rfl)) σ e
    rw [show losses σ x (e::es)=penalty σ x e + losses σ x es from rfl,add_assoc]
    exact l.join (ih x (fun _ => id) _)

theorem written (s : Spec) (F : Formula v) (x : Bits v) :
    Good (write s F x) (capacity s v) (start s v) (Capsule.stop s v) (F.loss x) := by
  have b : banded s (capacity s v) (start s v) := grid_ok _ _ _
  have a : Good (lead s v) (capacity s v) (start s v) (start s v) 0 :=
    prepare (fun _ => le_rfl) b (.refl _) false
  have w := run_good (run_good (close_good s x) true F.pos) false F.neg
  have h := a.join (w (fun _ => true) (fun _ _ => rfl) 0)
  rw [zero_add,add_zero] at h
  exact h

end
end Twin.Pledge

