import Twin.CapsulePayTest

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {σ : Bool} {x y : Bits v} {q : Fin 3} {V : Panel v}
    {B : Block s (Cols v)} {k : ℕ}

instance (σ : Bool) (x : Bits v) (e) : Decidable (hit σ x e) := by
  unfold hit
  infer_instance

def penalty (σ : Bool) (x : Bits v) (e : Triple v) := if hit σ x e then 0 else 1
def losses (σ : Bool) (x : Bits v) (l : List (Triple v)) := (l.map (penalty σ x)).sum
def Formula.loss (F : Formula v) (x : Bits v) := losses false x F.neg + losses true x F.pos

theorem clean {l : List (Triple v)} (a : ∀ e∈l,hit σ x e) : losses σ x l=0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have r : penalty σ x e=0 := if_pos (a _ (by simp))
    change penalty σ x e + losses σ x es=0
    rw [r,zero_add]
    exact ih (fun j z => a _ (.tail _ z))

theorem best (a : ∀ p,advance true V (grid s x p)) (σ : Bool) (e : Triple v) :
    ∃ p,(clause s σ e).Plan (capacity s v) V (grid s x p) (penalty σ x e) := by
  rw [penalty]
  split
  next r =>
    obtain ⟨j,b⟩ := r
    have h := clause_plan (a j) σ e
    rw [if_pos b] at h
    exact ⟨_,h⟩
  next r =>
    have h := clause_plan (a 0) σ e
    rw [if_neg (fun z => r ⟨0,z⟩)] at h
    exact ⟨_,h⟩

def continuation (s : Spec) (x : Bits v) (B : Block s (Cols v)) (k : ℕ) :=
  ∀ (y : Bits v), (∀ i,x i=true → y i=true) → ∀ q,
    B.Plan (capacity s v) (grid s y q) (stop s v) k

theorem line_plan (a : continuation s x B k) (σ : Bool) (es : List (Triple v)) :
    continuation s x (line s σ es B) (losses σ x es+k) := by
  induction es with
  | nil =>
    rw [line,show losses σ x []=0 by rfl,zero_add]
    exact a
  | cons e es ih =>
    intro y g q
    obtain ⟨p,r⟩ := best (s:=s) (V:=grid s y q) (x:=x)
      (fun _ => shift s g (.inl rfl)) σ e
    rw [line,show losses σ x (e::es)=penalty σ x e + losses σ x es from rfl,add_assoc]
    exact r.seq (ih x (fun _ => id) p)

theorem tail_plan (s : Spec) (x : Bits v) : continuation s x (tail s v) 0 := by
  intro y _ q
  have b : banded s (capacity s v) (stop s v) := grid_ok _ _ _
  have m : advance false (grid s y q) (stop s v) :=
    shift s (fun _ e => (Bool.false_ne_true e).elim) (.inr rfl)
  exact (spread b m true).seq (Plain.plan (fun _ => le_rfl) b (.refl _) false)

theorem create (s : Spec) (F : Formula v) (x : Bits v) :
    (circuit s F).Plan (capacity s v) (start s v) (stop s v) (F.loss x) := by
  have b : banded s (capacity s v) (start s v) := grid_ok _ _ _
  have a : (head s v).Plan (capacity s v) (start s v) (start s v) 0 :=
    Plain.plan (fun _ => le_rfl) b (.refl _) false
  have w := line_plan (line_plan (tail_plan s x) true F.pos) false F.neg
  have h := a.seq (w (fun _ => true) (fun _ _ => rfl) 0)
  rw [zero_add,add_zero] at h
  exact h

end Twin.Capsule

