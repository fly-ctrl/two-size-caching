import Twin.SeamSplice

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
namespace Joint
variable (h : Joint s L M n m)

def inL (J : Type) (e : I × Bool) : (I⊕J) × Bool := (Sum.inl e.1,e.2)
def inR (I : Type) (f : J × Bool) : (I⊕J) × Bool := (Sum.inr f.1,f.2)

omit [Fintype J] in
theorem left_at (e : I × Bool) (i : I) :
    (merge L M n m).active ((merge L M n m).atTime (inL J e)) (.inl i) ↔
    L.active (L.atTime e) i := by
  change (earlier n m (L.l i) ≤ earlier n m (L.atTime e) ∧
    earlier n m (L.atTime e)<earlier n m (L.r i)) ↔ _
  rw [← not_lt,earlier_inc,earlier_inc,not_lt]
  rfl

include h

theorem right_at (f : J × Bool) (j : J) :
    (merge L M n m).active ((merge L M n m).atTime (inR I f)) (.inr j) ↔
    M.active (M.atTime f) j := by
  change (laterAt (Line.length I) n m (M.l j) ≤ laterAt _ n m (M.atTime f) ∧
    laterAt _ n m (M.atTime f)<laterAt _ n m (M.r j)) ↔ _
  rw [← not_lt,later_inc h.a,later_inc h.a,not_lt]
  rfl

theorem first (e : I × Bool) (j : J) :
    (merge L M n m).active ((merge L M n m).atTime (inL J e)) (.inr j) ↔
    n≤L.atTime e ∧ M.l j<m := by
  change (laterAt (Line.length I) n m (M.l j) ≤ earlier n m (L.atTime e) ∧
    earlier n m (L.atTime e)<laterAt _ n m (M.r j)) ↔ _
  have g : m≤M.atTime (j,true) := h.all_right j
  unfold Line.l Line.r
  rw [← not_lt,h.cross e (j,false),h.cross e (j,true)]
  simp only [g,or_true,and_true,not_or,not_lt,not_le]

theorem last (f : J × Bool) (i : I) :
    (merge L M n m).active ((merge L M n m).atTime (inR I f)) (.inl i) ↔
    M.atTime f<m ∧ n≤L.r i := by
  change (earlier n m (L.l i) ≤ laterAt (Line.length I) n m (M.atTime f) ∧
    laterAt _ n m (M.atTime f)<earlier n m (L.r i)) ↔ _
  have g : ¬n≤L.atTime (i,false) := (h.all_left i).not_ge
  unfold Line.l Line.r
  rw [← not_lt,h.back_cross (i,false) f,h.back_cross (i,true) f]
  simp only [g,false_and,not_false_eq_true,true_and,and_comm]
end Joint

end
end Twin.Seam
