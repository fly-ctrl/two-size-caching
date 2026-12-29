import Twin.SeamPull

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
namespace Joint
variable (h : Joint s L M n m)
include h

theorem meet {w : (I⊕J) → ℝ} (a : (merge L M n m).LP C w) :
    back L n (w ∘ Sum.inl)+front M m (w ∘ Sum.inr)≤C := by
  apply le_trans _ (a.2 (n+m-1))
  rw [cut,Fintype.sum_sum_type]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    simp only [Function.comp_apply]
    split
    next p =>
      have z := h.all_left i
      have g : (merge L M n m).active (n+m-1) (.inl i) := by
        change earlier n m (L.l i)≤_ ∧ _<earlier n m (L.r i)
        unfold earlier
        split_ifs <;> omega
      rw [if_pos g]
    split
    · exact (a.1 (.inl i)).1
    exact le_rfl
  apply sum_le_sum
  intro j _
  simp only [Function.comp_apply]
  split
  next p =>
    have z := h.all_right j
    have l := h.a
    have g : (merge L M n m).active (n+m-1) (.inr j) := by
      change laterAt (Line.length I) n m (M.l j)≤_ ∧ _<laterAt (Line.length I) n m (M.r j)
      unfold laterAt
      split_ifs <;> omega
    rw [if_pos g]
  split
  · exact (a.1 (.inr j)).1
  exact le_rfl

end Joint

theorem profit_add (L : Line I) (M : Line J) (s n m) (w : (I⊕J) → ℝ) :
    (merge L M n m).profit s w = L.profit s (w ∘ Sum.inl)+M.profit s (w ∘ Sum.inr) := by
  rw [profit,Fintype.sum_sum_type]
  rfl

theorem value_add (L : Line I) (M : Line J) (s n m) (p : (I⊕J) → Bool) :
    (merge L M n m).value s p = L.value s (p ∘ Sum.inl)+M.value s (p ∘ Sum.inr) := by
  rw [Line.value,Fintype.sum_sum_type]
  rfl

end
end Twin.Seam

