import Twin.SharpClaims

/-! Rank-by-rank motion, used both for padding and for assignment of fixed bands. -/
namespace Twin.RankPath
open Row Series
variable {n k r : ℕ} {F : ℕ → Graph n} (s : Spec)

def selected (A : Fin k ↪o Fin n) := Finset.univ.image A

theorem card (A : Fin k ↪o Fin n) : (selected A).card = k := by
  rw [selected,Finset.card_image_of_injective _ A.injective,Finset.card_univ,Fintype.card_fin]

theorem sum (A : Fin k ↪o Fin n) (t : ℕ) :
    pre (mark s (selected A)) t = ∑ i, if (A i).val < t then s.L else 0 := by
  rw [mark_count]
  exact Finset.sum_image A.injective.injOn

theorem monotone (A B : Fin k ↪o Fin n) :
    below (mark s (selected A)) (mark s (selected B)) ↔ ∀ i, A i ≤ B i := by
  constructor
  · intro h i
    by_contra! lt
    have e := h (A i).val
    rw [sum,sum] at e
    apply (not_lt_of_ge e)
    apply Finset.sum_lt_sum
    · intro j _
      by_cases a : j < i
      · have p : (A j).val < (A i).val := A.strictMono a
        have q : (B j).val < (A i).val := (B.strictMono a).trans lt
        rw [if_pos p,if_pos q]
      · have p : ¬(A j).val < (A i).val := fun g => a (A.lt_iff_lt.mp g)
        rw [if_neg p]
        exact Nat.zero_le _
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [if_neg (lt_irrefl _),if_pos (show (B i).val < (A i).val from lt)]
      exact s.L_pos
  · intro h t
    rw [sum,sum]
    apply Finset.sum_le_sum
    intro i _
    have := h i
    split_ifs <;> omega

theorem free (G : Graph n) (A : Fin k ↪o Fin n) :
    G.Free (selected A) ↔ ∀ i j, i < j → G (A i) (A j) = false := by
  constructor
  · intro h i j lt
    exact Bool.eq_false_iff.mpr fun g => h _ _ (A.strictMono lt) g
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · intro h p q lt g hp hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact Bool.false_ne_true ((h i j (A.lt_iff_lt.mp lt)).symm.trans g)

def Steps (F : ℕ → Graph n) (k r : ℕ) :=
  ∃ A : ℕ → Fin k ↪o Fin n,
    (∀ t < r, ∀ i j, i < j → F t (A t i) (A t j) = false) ∧
      ∀ t, t+1 < r → ∀ i, A t i ≤ A (t+1) i

theorem iff (hr : 0 < r) : Has s F k r ↔ Steps F k r := by
  constructor
  · rintro ⟨S,h⟩
    have ex (t) (a : t < r) : ∃ A : Fin k ↪o Fin n, selected A = S t :=
      ⟨_,Finset.image_orderEmbOfFin_univ _ (h.localSet t (Nat.zero_le _) (by omega)).1⟩
    obtain ⟨U,_⟩ := ex 0 hr
    have ea (t) : ∃ A : Fin k ↪o Fin n, t < r → selected A = S t := by
      by_cases u : t < r
      · obtain ⟨A,e⟩ := ex t u
        exact ⟨A,fun _ => e⟩
      exact ⟨U,fun v => (u v).elim⟩
    choose A e using ea
    refine ⟨A,?_,?_⟩
    · intro t a
      rw [← free,e t a]
      exact (h.localSet t (Nat.zero_le _) (by omega)).2
    · intro t a
      rw [← monotone s,e t (by omega),e (t+1) a]
      exact h.move _ (Nat.zero_le _) (by omega)
  · rintro ⟨A,h,b⟩
    exact ⟨fun t => selected (A t),⟨fun t _ a => ⟨card _,(free _ _).mpr (h t (by omega))⟩,
      fun t _ a => (monotone s _ _).mpr (b t (by omega))⟩⟩

end Twin.RankPath
