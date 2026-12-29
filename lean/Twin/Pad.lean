import Twin.Cache

namespace Twin.Line
open Classical
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {C : ℕ} (a : L.Word s)

theorem Word.off (a : L.Word s) (p : I → Bool) (t : ℕ) (h : length I ≤ t) :
    L.useAt p t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi : ¬ L.active t i := fun g =>
    (not_lt.mpr h) (lt_trans g.2 (a.bound (i,true)))
  simp [hi]

theorem optional (L : Line I) (p : I → Bool) (e : I × Bool) :
    L.service false p e = L.useAt p (L.atTime e) := by
  apply Finset.sum_congr rfl
  intro i _
  cases h : p i <;> simp

theorem Word.optional_iff (a : L.Word s) (p : I → Bool) :
    L.Possible false p C ↔ L.Fits p C := by
  constructor
  · intro g t
    by_cases h : t < length I
    · obtain ⟨e,rfl,_⟩ := a.covers t h
      rw [← optional]
      exact g e
    rw [a.off p t (le_of_not_gt h)]
    exact Nat.zero_le _
  · intro g e
    rw [optional]
    exact g _

theorem Word.bypass (ne : Nonempty I) (C Z : ℕ) :
    a.input.CacheYes s false C (L.budget s Z) ↔ L.PathYes s C Z := by
  rw [a.cache_iff ne, PathYes]
  apply exists_congr
  intro p
  rw [a.optional_iff]

abbrev More (I : Type) [Fintype I] := I ⊕ Fin (length I)

/-- Include a final guard pair as well. This gives a word of exactly triple length. -/
def pad (L : Line I) (s : Spec) : Line (More I) where
  atTime := fun (i,b) => match i with
    | .inl j => 3 * L.atTime (j,b)
    | .inr t => 3 * t.val + (if b then 2 else 1)
  size := Sum.elim L.size (fun _ => s.b)

theorem more_length (I : Type) [Fintype I] : length (More I) = 3 * length I := by
  unfold More length
  rw [Fintype.card_sum, Fintype.card_fin]
  ring

@[simp] theorem original_time (L : Line I) (s : Spec) (j : I) (b : Bool) :
    (L.pad s).atTime (.inl j,b) = 3 * L.atTime (j,b) := rfl
@[simp] theorem guard_time (L : Line I) (s : Spec) (t : Fin (length I)) (b : Bool) :
    (L.pad s).atTime (.inr t,b) = 3 * t.val + (if b then 2 else 1) := rfl

theorem Word.expanded (a : L.Word s) : (L.pad s).Word s := by
  constructor
  · rintro (i|t)
    · change 3 * L.l i < 3 * L.r i
      have := a.order i
      omega
    · change 3 * t.val + 1 < 3 * t.val + 2
      omega
  · rintro ⟨i|t,b⟩
    · rw [original_time, more_length]
      have := a.bound (i,b)
      omega
    · rw [guard_time, more_length]
      split <;> omega
  · rintro ⟨i|t,b⟩ ⟨j|u,d⟩ h
    · rw [original_time, original_time] at h
      have e := a.unique (show L.atTime (i,b) = L.atTime (j,d) by omega)
      cases e
      rfl
    · rw [original_time, guard_time] at h
      split at h <;> omega
    · rw [guard_time, original_time] at h
      split at h <;> omega
    · rw [guard_time, guard_time] at h
      cases b <;> cases d <;> simp at h ⊢ <;> omega
  · rintro (i|t)
    · exact a.sizes i
    · exact Or.inr rfl

theorem active_old (j : I) (t o : ℕ) (h : o < 3) :
    (L.pad s).active (3*t+o) (.inl j) ↔ L.active t j := by
  change 3*L.l j ≤ 3*t+o ∧ 3*t+o < 3*L.r j ↔ _
  unfold active
  omega

theorem active_guard (u : Fin (length I)) (v : ℕ) :
    (L.pad s).active v (.inr u) ↔ v = 3*u.val+1 := by
  change 3*u.val+1 ≤ v ∧ v < 3*u.val+2 ↔ _
  omega

variable (p : More I → Bool)

/-- At a guard service the original hit intervals coexist with one full guard,
regardless of whether the guard itself scores a hit. -/
theorem guard_service (t : Fin (length I)) (b : Bool) :
    (L.pad s).service true p (.inr t,b) = L.useAt (p ∘ Sum.inl) t.val + s.b := by
  rw [service, Fintype.sum_sum_type, guard_time]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have e := active_old (L:=L) (s:=s) i t.val (if b then 2 else 1)
      (by split <;> omega)
    have sz : (L.pad s).size (.inl i) = L.size i := rfl
    simp only [e, sz, Function.comp_apply]
    by_cases g : p (.inl i) = true <;> simp [g]
  · calc
      _ = ∑ j : Fin (length I), if j = t then s.b else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [active_guard]
        by_cases g : j = t
        · subst j
          simp [pad]
        have e : j.val ≠ t.val := fun h => g (Fin.ext h)
        have h : 3*t.val + (if b then 2 else 1) ≠ 3*j.val+1 := by split <;> omega
        simp [h,g]
      _ = _ := by simp

theorem old_service (a : L.Word s) (i : I) (b : Bool) :
    (L.pad s).service true p (.inl i,b) ≤ L.useAt (p ∘ Sum.inl) (L.atTime (i,b)) + s.b := by
  rw [service, Fintype.sum_sum_type, original_time]
  have e : ∀ j : Fin (length I), 3*L.atTime (i,b) ≠ 3*j.val+1 := by intro j; omega
  have safe : ∀ j : Fin (length I), ¬(L.pad s).active (3*L.atTime (i,b)) (.inr j) :=
    fun j h => e j ((active_guard _ _).mp h)
  simp only [safe, and_false, false_and, or_false,
    Sum.inr_ne_inl, ↓reduceIte, Finset.sum_const_zero, add_zero, true_and, Sum.inl.injEq]
  have aux : (∑ j : I, if j = i then s.b else 0) = s.b := by simp
  calc
    _ ≤ L.useAt (p ∘ Sum.inl) (L.atTime (i,b)) +
        ∑ j : I, (if j = i then s.b else 0) := by
      rw [useAt, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have g : (L.pad s).active (3*L.atTime (i,b)) (.inl j) ↔
          L.active (L.atTime (i,b)) j := active_old j _ 0 (by omega)
      simp only [g]
      have sz : (L.pad s).size (.inl j) = L.size j := rfl
      have := s.small (a.sizes j)
      rw [sz]
      simp only [Function.comp_apply]
      grind
    _ = _ := by rw [aux]

theorem Word.forced_iff (a : L.Word s) (p : More I → Bool) :
    (L.pad s).Possible true p (C+s.b) ↔ L.Fits (p ∘ Sum.inl) C := by
  constructor
  · intro h t
    by_cases g : t < length I
    · specialize h (.inr ⟨t,g⟩,false)
      rw [guard_service] at h
      exact Nat.le_of_add_le_add_right h
    rw [a.off _ _ (le_of_not_gt g)]
    exact Nat.zero_le _
  · rintro h ⟨i|u,b⟩
    · exact (old_service p a i b).trans (Nat.add_le_add_right (h _) _)
    · rw [guard_service]
      exact Nat.add_le_add_right (h _) _

def guardValue (I : Type) [Fintype I] (s : Spec) := length I * s.cb

theorem pad_value :
    (L.pad s).value s p = L.value s (p ∘ Sum.inl) +
    ∑ t : Fin (length I), if p (.inr t) then s.cb else 0 := by
  rw [value, Fintype.sum_sum_type]
  simp [pad, value]

theorem Word.mandatory (ne : Nonempty I) (C Z : ℕ) :
    a.expanded.input.CacheYes s true (C+s.b) ((L.pad s).budget s (Z+guardValue I s)) ↔
    L.PathYes s C Z := by
  have n : Nonempty (More I) := ne.map Sum.inl
  rw [a.expanded.cache_iff n, PathYes]
  have eq : (∑ _ : Fin (length I), s.cb) = guardValue I s := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [guardValue]
  constructor
  · rintro ⟨q,h,g⟩
    rw [pad_value] at g
    have le : (∑ t : Fin (length I), if q (.inr t) then s.cb else 0) ≤ guardValue I s := by
      rw [← eq]
      apply Finset.sum_le_sum
      intro j _
      split <;> omega
    exact ⟨_, (a.forced_iff q).mp h, by omega⟩
  · rintro ⟨q,h,g⟩
    let y : More I → Bool := Sum.elim q (fun _ => true)
    refine ⟨y, (a.forced_iff y).mpr h, ?_⟩
    rw [pad_value]
    have yq : y ∘ Sum.inl = q := rfl
    have yt (t : Fin (length I)) : y (.inr t) = true := rfl
    simp only [yt, ↓reduceIte, eq, yq]
    exact Nat.add_le_add_right g _

end Twin.Line
