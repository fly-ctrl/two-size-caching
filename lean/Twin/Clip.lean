import Twin.Locations

/-! Repair an arbitrary projected solution. Trim only at the start of the
interval being charged. This accounts for each overloaded gap at most once. -/
namespace Twin.Line
noncomputable section
variable {I : Type} [Fintype I] (L : Line I) (C : ℕ)

theorem latest (t : ℕ) (p : I → Prop) (h : ∃ i, L.active t i ∧ p i) :
    ∃ j, L.active t j ∧ p j ∧ ∀ i, L.active t i → p i → L.active (L.l j) i := by
  classical
  let s := Finset.univ.filter (fun i => L.active t i ∧ p i)
  have ne : s.Nonempty := by
    obtain ⟨i,b⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  obtain ⟨j,u,v⟩ := Finset.exists_max_image s L.l ne
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp u).2
  refine ⟨j,a,b,fun i l g => ⟨v i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,g⟩),?_⟩⟩
  exact a.1.trans_lt l.2

def drop (p : I → Bool) (i : I) : Bool := p i && decide (L.useAt p (L.l i) ≤ C)

theorem drop_fits (p) : L.Fits (L.drop C p) C := by
  intro t
  by_cases e : ∃ i, L.active t i ∧ L.drop C p i = true
  · obtain ⟨j,_,b,h⟩ := L.latest t (fun i => L.drop C p i = true) e
    have m (i) : L.drop C p i = true ↔ p i = true ∧ L.useAt p (L.l i) ≤ C := by simp [drop]
    refine le_trans ?_ ((m j).mp b).2
    apply Finset.sum_le_sum
    intro i _
    by_cases u : L.drop C p i = true ∧ L.active t i
    · simp only [u.1,↓reduceIte,u.2,((m i).mp u.1).1,h i u.2 u.1,le_refl]
    split_ifs <;> first | exact Nat.zero_le _ | tauto
  · have a : L.useAt (L.drop C p) t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs <;> first | rfl | exact (e ⟨i,by assumption,by assumption⟩).elim
    rw [a]
    omega

def excess (x : I → ℝ) (t : ℕ) := max 0 (L.cut x t-C)

def shave (x : I → ℝ) (i : I) := min (x i) (L.excess C x (L.l i))

def clip (x : I → ℝ) (i : I) := x i - L.shave C x i

theorem clip_good {x} (h : L.box x) (i) :
    0 ≤ L.clip C x i ∧ L.clip C x i ≤ x i := by
  have e : 0 ≤ L.excess C x (L.l i) := le_max_left _ _
  unfold clip shave
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  exact sub_le_self _ (le_min (h i).1 e)

theorem clip_lp {x} (h : L.box x) : L.LP C (L.clip C x) := by
  classical
  have good := L.clip_good C h
  have box : L.box (L.clip C x) := fun i => ⟨(good i).1,(good i).2.trans (h i).2⟩
  refine ⟨box,?_⟩
  intro t
  by_cases e : ∃ i, L.active t i ∧ 0 < L.clip C x i
  · obtain ⟨j,a,b,q⟩ := L.latest t (fun i => 0 < L.clip C x i) e
    have ident : L.clip C x j + L.excess C x (L.l j) = x j := by
      unfold clip shave at b ⊢
      rw [min_eq_right (by by_contra! g; rw [min_eq_left g.le,sub_self] at b; exact lt_irrefl _ b)]
      exact sub_add_cancel _ _
    have le : L.cut (L.clip C x) t + L.excess C x (L.l j) ≤ L.cut x (L.l j) := by
      have one : L.excess C x (L.l j) =
          ∑ i, if i=j then L.excess C x (L.l j) else 0 := by simp
      rw [one,cut,cut,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases u : i = j
      · subst i; rw [if_pos a,if_pos rfl,if_pos (q j a b),ident]
      rw [if_neg u,add_zero]
      by_cases active : L.active t i ∧ 0 < L.clip C x i
      · rw [if_pos active.1,if_pos (q i active.1 active.2)]
        exact (good i).2
      have d := (good i).1
      have y := (h i).1
      have small (u : L.active t i) : L.clip C x i ≤ 0 := le_of_not_gt (fun p => active ⟨u,p⟩)
      split
      · next u => exact (small u).trans (by split <;> linarith)
      split <;> linarith
    have z : L.cut x (L.l j)-C ≤ L.excess C x (L.l j) := le_max_right _ _
    linarith
  rw [cut,Finset.sum_eq_zero]
  · positivity
  intro i _
  split
  · next h => exact le_antisymm (le_of_not_gt fun a => e ⟨i,h,a⟩) (good i).1
  rfl

variable {L C} {s : Spec}

theorem Word.weak {x} {f : Bool} (a : L.Word s) (h : L.relax f C x) : L.LP C x := by
  cases f
  · exact h
  change L.forcedLP C x at h
  refine ⟨h.1,?_⟩
  intro t
  by_cases u : t < length I
  · obtain ⟨e,rfl,_⟩ := a.covers t u
    apply le_trans _ (h.2 e)
    apply Finset.sum_le_sum
    intro i _
    have b := h.1 i
    split_ifs <;> first | rfl | linarith
  have off (i : I) : ¬L.active t i := fun v => u (v.2.trans (a.bound (i,true)))
  simp [cut,off]

end
end Twin.Line
