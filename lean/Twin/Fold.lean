import Twin.PriceRows

/-! Suppress the subslots in a comparison network on the same identities.
Only straight copies are used in the fractional certificate. -/
namespace Twin.Calendar
open Net
def shrink (e : Job) : Job := ⟨e.l,e.i/10,e.r,e.j/10,e.d⟩
def fold (K : Net) : Net where
  Id := K.Id
  num := K.num
  job i := shrink (K.job i)
def direct (n : ℕ) (e : Job) :=
  ∃ c, 1 ≤ c ∧ c ≤ n ∧ e.i=10*c+5 ∧ e.j=10*c+1

variable {s : Spec} {K N : Net} {n u v T C t r : ℕ}
theorem fold_good (h : K.Good s (width n) u v) :
    (fold K).Good s (n+1) u v := by
  refine ⟨h.bounds,?_,h.sizes,h.span⟩
  intro i
  have a := h.cols i
  unfold width at a
  change (K.job i).i/10 ≤ n+1 ∧ (K.job i).j/10 ≤ n+1
  omega

theorem compress_vis {e : Job} (h : direct n e) (a : visible e t r) :
    visible (shrink e) t (col r) := by
  obtain ⟨c,_,_,i,j⟩ := h
  simp only [visible,shrink,col] at *
  omega

theorem restore_vis {e : Job} (h : direct n e) (a : visible (shrink e) t r)
    (c : ℕ) (b : (r=0 ∧ c=n+1) ∨ (0<r ∧ c=min r (n+1))) {w : ℕ} (g : 6 ≤ w) (y : w ≤ 7) :
    visible e (if r=0 then t-1 else t) (10*c+w) := by
  obtain ⟨d,_,_,i,j⟩ := h
  simp only [visible,shrink] at *
  split_ifs <;> omega

noncomputable section
def restricted (n : ℕ) (K : Net) (f : K.Id → ℝ) :=
  ∀ i, f i ≠ 0 → direct n (K.job i)

theorem projects {f : K.Id → ℝ} (a : K.Good s (width n) 0 T)
    (z : restricted n K f) (q : ((fold K).splitLine (n+1)).LP C f) :
    (K.splitLine (width n)).LP C f := by
  refine a.lp.mpr ⟨q.1,fun t r => ?_⟩
  apply le_trans _ (((fold_good a).lp.mp q).2 t (col r))
  unfold amount
  change (∑ i : K.Id, if visible (K.job i) t r then f i else 0) ≤
    ∑ i : K.Id, if visible (shrink (K.job i)) t (col r) then f i else 0
  apply Finset.sum_le_sum
  intro i _
  by_cases b : f i = 0
  · simp [b]
  have d := z i b
  by_cases e : visible (K.job i) t r
  · simp [e,compress_vis d e]
  rw [if_neg e];split
  · exact (q.1 i).1
  exact le_rfl

theorem lift_cut {f : K.Id → ℝ} (a : K.Good s (width n) 0 T)
    (z : restricted n K f) (box : (K.splitLine (width n)).box f)
    (q : ∀ r, 1 ≤ r → r ≤ n+1 → ∀ t, t ≤ T → ∃ w,
      6 ≤ w ∧ w ≤ 7 ∧ K.amount f t (10*r+w) ≤ C) :
    ((fold K).splitLine (n+1)).LP C f := by
  refine (fold_good a).lp.mpr ⟨box,fun t r => ?_⟩
  by_cases x : T < t
  · have g : (fold K).amount f t r=0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      unfold visible
      have := (fold_good a).bounds i; omega
    rw [g]; positivity
  let d := if r=0 then t-1 else t
  let c := if r=0 then n+1 else min r (n+1)
  have b : (r=0 ∧ c=n+1) ∨ (0<r ∧ c=min r (n+1)) := by unfold c;split <;> omega
  obtain ⟨w,g,h,o⟩ := q c (by omega) (by omega) d (by unfold d;split <;> omega)
  apply le_trans _ o
  unfold amount
  change (∑ i : K.Id, if visible (shrink (K.job i)) t r then f i else 0) ≤
     ∑ i : K.Id, if visible (K.job i) d (10*c+w) then f i else 0
  apply Finset.sum_le_sum
  intro i _
  by_cases m : f i = 0
  · simp [m]
  by_cases p : visible (shrink (K.job i)) t r
  · have w' : visible (K.job i) d (10*c+w) := restore_vis (z i m) p c b g h
    simp [p,w']
  rw [if_neg p];split
  · exact (box i).1
  exact le_rfl

end
end Twin.Calendar
