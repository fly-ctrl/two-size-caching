import Twin.Series

/-!
Represent a finite-domain binary constraint system by one column per active
value of a slot. Unused columns are universal in the conflict graph. The
rank of a slot separates it from every other slot at all times.
-/
namespace Twin
open Row

structure Layout (I V : Type) [Fintype I] (n : ℕ) where
  number : Number I
  loc : ℕ → I → V → Fin n
  separate : ∀ t u i j x y, number.code i < number.code j →
    loc t i x < loc u j y
  inject : ∀ t i, Function.Injective (loc t i)
  allow : ℕ → I → V → I → V → Bool

namespace Layout

variable {I V : Type} [Fintype I] {n : ℕ} (D : Layout I V n)

def Valid (t : ℕ) (f : I → V) :=
  ∀ i j, i ≠ j → D.allow t i (f i) j (f j) = true

theorem unique {t : ℕ} {i j : I} {x y : V}
    (e : D.loc t i x = D.loc t j y) : i = j ∧ x = y := by
  rcases lt_trichotomy (D.number.code i) (D.number.code j) with l|g|r
  · exact ((D.separate _ _ _ _ _ _ l).ne e).elim
  · have eq := D.number.unique g
    subst j
    exact ⟨rfl,D.inject _ _ e⟩
  · exact ((D.separate _ _ _ _ _ _ r).ne e.symm).elim

def select (t : ℕ) (f : I → V) : Finset (Fin n) :=
  Finset.univ.image fun i => D.loc t i (f i)

theorem diff (t : ℕ) (f : I → V) : Function.Injective (fun i => D.loc t i (f i)) :=
  fun _ _ e => (D.unique e).1

theorem size (t : ℕ) (f : I → V) :
    (D.select t f).card = Fintype.card I := by
  rw [select,Finset.card_image_of_injective _ (D.diff t f),Finset.card_univ]

theorem prefix_count (s : Spec) (t : ℕ) (f : I → V) (r : ℕ) :
    pre (mark s (D.select t f)) r =
      ∑ i, if (D.loc t i (f i)).val < r then s.L else 0 := by
  calc
    _ = ∑ v ∈ D.select t f, if v.val < r then s.L else 0 := by
      rw [← Finset.univ_inter (D.select t f), ← Finset.sum_ite_mem]
      unfold pre mark
      apply Finset.sum_congr rfl
      intro v _
      simp only [Finset.univ_inter]
      split_ifs <;> rfl
    _ = _ := Finset.sum_image (D.diff t f).injOn

theorem moves (s : Spec) (t u : ℕ) (f g : I → V) :
    below (mark s (D.select t f)) (mark s (D.select u g)) ↔
      ∀ i, D.loc t i (f i) ≤ D.loc u i (g i) := by
  constructor
  · intro a i
    by_contra! lt
    let r := (D.loc t i (f i)).val
    have h := a r
    rw [D.prefix_count,D.prefix_count] at h
    apply (not_lt_of_ge h)
    apply Finset.sum_lt_sum
    · intro j _
      by_cases e : (D.loc t j (f j)).val < r
      · have l : D.number.code j < D.number.code i := by
          rcases lt_trichotomy (D.number.code j) (D.number.code i) with l|l|l
          · exact l
          · have q := D.number.unique l
            subst j
            exact (lt_irrefl _ e).elim
          · exact ((D.separate t t i j (f i) (f j) l).not_ge (show
              D.loc t j (f j) ≤ D.loc t i (f i) from le_of_lt e)).elim
        have e' : (D.loc u j (g j)).val < r := D.separate _ _ _ _ _ _ l
        rw [if_pos e,if_pos e']
      · rw [if_neg e]
        exact Nat.zero_le _
    · refine ⟨i,Finset.mem_univ _,?_⟩
      have e : (D.loc u i (g i)).val < r := lt
      rw [if_pos e,if_neg (lt_irrefl r)]
      exact s.L_pos
  · intro h r
    rw [D.prefix_count,D.prefix_count]
    apply Finset.sum_le_sum
    intro i _
    have l := h i
    split_ifs <;> omega

end Layout
end Twin
