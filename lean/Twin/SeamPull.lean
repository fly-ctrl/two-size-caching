import Twin.SeamActive

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

theorem all_events {P : I → ℝ} (w : L.Word s) (a : L.box P)
    (h : ∀ e,L.cut P (L.atTime e)≤C) : L.LP C P := by
  refine ⟨a,?_⟩
  intro t
  by_cases l : t<Line.length I
  · obtain ⟨e,rfl,_⟩ := w.covers t l
    exact h e
  have g (i) : ¬L.active t i := fun p => l (p.2.trans (w.bound (i,true)))
  simp [cut,g]

theorem event_sum {E : Type} [Fintype E] (R : Line E) (x : E → ℝ)
    (e) (x0 : R.box x) : 0≤R.cut x (R.atTime e) := by
  apply sum_nonneg
  intro i _
  split
  · exact (x0 i).1
  exact le_rfl

namespace Joint
variable (h : Joint s L M n m) {w : (I⊕J) → ℝ}
include h
theorem pull (a : (merge L M n m).LP C w) :
    L.LP C (w ∘ Sum.inl) ∧ M.LP C (w ∘ Sum.inr) := by
  constructor
  · refine all_events h.left (fun j => a.1 (.inl j)) ?_
    intro e
    have k := a.2 ((merge L M n m).atTime (inL J e))
    rw [cut,Fintype.sum_sum_type] at k
    simp only [cut,Function.comp_apply,left_at] at k ⊢
    refine le_trans (le_add_of_nonneg_right ?_) k
    apply sum_nonneg
    intro j _
    split
    · exact (a.1 (.inr j)).1
    exact le_rfl
  refine all_events h.right (fun j => a.1 (.inr j)) ?_
  intro f
  have k := a.2 ((merge L M n m).atTime (inR I f))
  rw [cut,Fintype.sum_sum_type] at k
  simp only [cut,Function.comp_apply,h.right_at] at k ⊢
  refine le_trans (le_add_of_nonneg_left ?_) k
  apply sum_nonneg
  intro j _
  split
  · exact (a.1 (.inl j)).1
  exact le_rfl
end Joint

end
end Twin.Seam

