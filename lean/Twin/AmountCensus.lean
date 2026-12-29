import Twin.AmountScope

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
open Classical

def below (s : Spec) (Z : ℕ) :=
  (range Z).filter fun z => sumFee s z ∧ allowed s (Z-z)

def counted (R : ℕ → Prop) (Z : ℕ) :=
  (range (Z+1)).filter fun z => R z

theorem listedValues (h : sumFee s Z) {R : ℕ → Prop} (a : ∀ z,R z ↔ rule s P Z z) :
    counted R Z=if P then insert Z (below s Z) else below s Z := by
  ext z
  simp only [counted,below,mem_filter,mem_range,mem_ite,mem_insert,a,
    Nat.lt_succ_iff]
  by_cases g : z=Z
  · subst z
    rw [apex h]
    by_cases b : P <;> simp [b]
  rw [rule,admissible]
  have : (z≤Z)=(z<Z) := propext (by omega)
  by_cases b : P <;> simp [b,g,this]

theorem totalValues (h : sumFee s Z) {R : ℕ → Prop} (a : ∀ z,R z ↔ rule s P Z z) :
    (counted R Z).card=(below s Z).card+if P then 1 else 0 := by
  rw [listedValues h a]
  have b : Z∉below s Z := by simp [below]
  split
  · exact card_insert_of_notMem b
  simp

namespace Exact
variable (e : Exact P s L C Z x)
include e
theorem count_path :
    (counted (found L s C) Z).card=(below s Z).card+if P then 1 else 0 :=
  totalValues e.fee fun z => (e.amounts z).1

theorem count_stable :
    (counted (stable L s C) Z).card=(below s Z).card+if P then 1 else 0 :=
  totalValues e.fee fun z => (e.amounts z).2.1

theorem parity :
    (counted (found L s C) Z).card%2≠(below s Z).card%2 ↔ P := by
  rw [e.count_path]
  by_cases a : P
  · simp only [a,↓reduceIte,iff_true]
    omega
  simp [a]

theorem all (p : I → Bool) (b : L.Fits p C) : L.value s p≤Z :=
  (e.no p b).1.1

theorem threshold : L.PathYes s C Z ↔ P := by
  constructor
  · rintro ⟨p,g,l⟩
    exact (e.no p g).2 (le_antisymm (e.all p g) l)
  intro a
  obtain ⟨p,g,l⟩ := (e.amounts _).1.mpr ((apex e.fee _).mpr a)
  exact ⟨_,g,l.ge⟩

end Exact

end
end Twin.Amount

