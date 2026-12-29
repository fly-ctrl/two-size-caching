import Twin.Middle

namespace Twin.Echo
noncomputable section
open Line Classical
variable {I : Type} [Fintype I] {d R C : ℕ} {L : Line I} {s : Spec} (a : L.Word s)
variable {z : I → ℝ}

omit [Fintype I] in
theorem together_box (s : Spec) (d R : ℕ) (h : L.box z) :
    (line d R L s).box (together s d R z) := by
  rintro (i|j)
  · exact h i
  exact ⟨Nat.cast_nonneg _,le_rfl⟩

include a

theorem old_request (hd : 0 < d) (h : L.LP C z) (i : I) (v : Bool) :
    (line d R L s).serveFrac (together s d R z) (.inl i,v) ≤ (width s d C:ℝ) := by
  rw [serveFrac,Fintype.sum_sum_type]
  have aux (j : (I × Bool) × Fin R × Fin d) :
      ¬(line d R L s).active ((line d R L s).atTime (.inl i,v)) (.inr j) :=
    old_only s L d R _ j
  simp only [Sum.inr_ne_inl,aux,↓reduceIte,Finset.sum_const_zero,add_zero]
  have sum : (∑ j : I, if j=i then (s.b:ℝ) else 0) = (s.b:ℝ) := by simp
  apply le_trans (b:=L.cut z (L.atTime (i,v)) + ∑ j : I, if j=i then (s.b:ℝ) else 0)
  · rw [cut,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have eq : (line d R L s).active ((line d R L s).atTime (.inl i,v)) (.inl j)
        ↔ L.active (L.atTime (i,v)) j := original s L j (step_pos d R)
    have le : ((line d R L s).size (.inl j):ℝ) ≤ s.b := Nat.cast_le.mpr (s.small (a.sizes j))
    have pos := (h.1 j).1
    simp only [Sum.inl.injEq,eq,together,Sum.elim_inl]
    split_ifs <;> linarith
  rw [sum,width,Nat.cast_add]
  exact add_le_add (h.2 _) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hd))

theorem at_group (h : L.LP C z) (e : I × Bool) (j : Fin R) (i : Fin d) (v : Bool) :
    (line d R L s).serveFrac (together s d R z) (.inr (e,j,i),v) ≤ (width s d C:ℝ) := by
  rw [serveFrac,Fintype.sum_sum_type,width,Nat.cast_add]
  apply add_le_add
  · apply le_trans _ (h.2 (L.atTime e))
    unfold cut
    apply Finset.sum_le_sum
    intro m _
    have eq : (line d R L s).active ((line d R L s).atTime (.inr (e,j,i),v)) (.inl m)
        ↔ L.active (L.atTime e) m := original s L m (inside j i v).2
    simp only [Sum.inl_ne_inr,eq,↓reduceIte,together,Sum.elim_inl,le_refl]
  · have all : ((d*s.b:ℕ):ℝ) =
        ∑ y : (I × Bool) × Fin R × Fin d, if y.1=e ∧ y.2.1=j then (s.b:ℝ) else 0 := by
      rw [group_sum e j (fun _ : (I × Bool) × Fin R × Fin d => (s.b:ℝ))]
      simp
    rw [all]
    apply Finset.sum_le_sum
    intro y _
    by_cases b : y.1=e ∧ y.2.1=j
    · rw [if_pos b]
      split_ifs <;> first | rfl | positivity
    have u : Sum.inr y ≠ (.inr (e,j,i) : Id I d R) := fun h => b (by
      obtain rfl := Sum.inr.inj h
      exact ⟨rfl,rfl⟩)
    have p := mt (only_block a e j i v y) b
    simp [u,p,b]

theorem lift (d R : ℕ) (f : Bool) (hd : 0 < d) (h : L.LP C z) :
    (line d R L s).relax f (width s d C) (together s d R z) := by
  have q : (line d R L s).forcedLP (width s d C) (together s d R z) := by
    refine ⟨together_box _ _ _ h.1,?_⟩
    rintro ⟨i|⟨e,j,i⟩,v⟩
    · exact old_request a hd h i v
    exact at_group a h e j i v
  cases f
  · exact (word d R a).weak (f:=true) q
  exact q

end
end Twin.Echo
