import Twin.BothPolicies

/-! Glue two local strict orders agreeing on their intersection. For a
fixed number of predecessors in the intersection, put the new items
before the old ones. The common item, if any, is last in such a group. -/
namespace Twin.Calendar
open Finset

namespace Merge
variable {I : Type} [Fintype I]
    (F G : I → ℕ) (A B : I → Prop) [DecidablePred A] [DecidablePred B]

def bound (F G : I → ℕ) := (∑ i, F i) + (∑ i, G i) + 1
def pred (F : I → ℕ) (J : Finset I) (i : I) := (J.filter fun j => F j < F i).card
def common := univ.filter (fun i => A i ∧ B i)

def mix (i : I) :=
  let J := common A B
  let w := bound F G
  if A i then (2*pred F J i+1)*w + F i else (2*pred G J i)*w + G i

variable {F G A B} {x y : I} {J : Finset I}

theorem lt_left (F G : I → ℕ) (i : I) : F i < bound F G := by
  have f : F i ≤ ∑ j, F j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bound; omega

theorem lt_right (F G : I → ℕ) (i : I) : G i < bound F G := by
  have f : G i ≤ ∑ j, G j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bound; omega

omit [Fintype I] in
theorem monotone (h : F x < F y) : pred F J x ≤ pred F J y :=
  card_le_card (fun _ c => mem_filter.mpr ⟨(mem_filter.mp c).1,lt_trans (mem_filter.mp c).2 h⟩)

omit [Fintype I] in
theorem raises (h : F x < F y) (a : x ∈ J) : pred F J x < pred F J y := by
  apply card_lt_card
  have sub : J.filter (fun j => F j < F x) ⊆ J.filter (fun j => F j < F y) :=
    fun _ c => mem_filter.mpr ⟨(mem_filter.mp c).1,lt_trans (mem_filter.mp c).2 h⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨x,mem_filter.mpr ⟨a,h⟩,by simp⟩

include B in
theorem keep (h : F x < F y) (a : A x) (b : A y) :
    mix F G A B x < mix F G A B y := by
  simp only [mix,if_pos a,if_pos b]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (monotone h)) 1)) _)
    (Nat.add_lt_add_left h _)

theorem glue (hf : Function.Injective F) (hg : Function.Injective G)
    (e : ∀ i j, A i → B i → A j → B j → F i < F j → G i < G j) :
    Function.Injective (mix F G A B) ∧
    ∀ i j, B i → B j → G i < G j → mix F G A B i < mix F G A B j := by
  let J := common A B
  have mem (i : I) : i ∈ J ↔ A i ∧ B i := by simp [J,common]
  have rev (i j : I) (a : A i) (b : B i) (c : A j) (d : B j) (h : G i < G j) :
      F i < F j := by
    rcases lt_trichotomy (F i) (F j) with g|g|g
    · exact g
    · exact (h.ne (congrArg G (hf g))).elim
    exact (asymm h (e _ _ c d a b g)).elim
  have eq (i : I) (a : A i) (b : B i) : pred F J i = pred G J i := by
    unfold pred
    apply congrArg Finset.card
    ext j
    rw [mem_filter,mem_filter,mem]
    exact and_congr_right fun h => ⟨e j i h.1 h.2 a b,rev j i h.1 h.2 a b⟩
  have young (i j : I) (a : ¬ A i) (b : ¬ A j) (h : G i < G j) :
      mix F G A B i < mix F G A B j := by
    simp only [mix,if_neg a,if_neg b]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (monotone h))) _) (Nat.add_lt_add_left h _)
  constructor
  · intro i j h
    by_cases a : A i <;> by_cases b : A j
    · rcases lt_trichotomy (F i) (F j) with g|g|g
      · exact ((keep g a b).ne h).elim
      · exact hf g
      exact ((keep g b a).ne h.symm).elim
    · simp only [mix,if_pos a,if_neg b] at h
      rcases lt_or_ge (pred F J i) (pred G J j) with d|d
      · exact (ne_of_lt (Rank.radix (by unfold J at d; omega) (lt_left F G i)) h).elim
      exact (ne_of_lt (Rank.radix (by unfold J at d; omega) (lt_right F G j)) h.symm).elim
    · simp only [mix,if_neg a,if_pos b] at h
      rcases lt_or_ge (pred F J j) (pred G J i) with d|d
      · exact (ne_of_lt (Rank.radix (by unfold J at d; omega) (lt_left F G j)) h.symm).elim
      exact (ne_of_lt (Rank.radix (by unfold J at d; omega) (lt_right F G i)) h).elim
    rcases lt_trichotomy (G i) (G j) with g|g|g
    · exact ((young _ _ a b g).ne h).elim
    · exact hg g
    exact ((young _ _ b a g).ne h.symm).elim
  intro i j ai aj d
  by_cases a : A i <;> by_cases b : A j
  · exact keep (rev _ _ a ai b aj d) a b
  · simp only [mix,if_pos a,if_neg b]
    apply Rank.radix _ (lt_left F G i)
    have u := eq _ a ai
    have l := raises d ((mem _).mpr ⟨a,ai⟩)
    unfold J at u l; omega
  · simp only [mix,if_neg a,if_pos b]
    apply Rank.radix _ (lt_right F G i)
    have u := eq _ b aj
    have l := monotone (J:=J) d
    unfold J at u l; omega
  exact young _ _ a b d

end Merge
end Twin.Calendar
