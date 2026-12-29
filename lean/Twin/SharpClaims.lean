import Twin.Supplied

/-!
The first block is chosen from the alphabet and the capacity alone.
The same block works for every graph sequence. Answers determine both minima
exactly, with a concrete non-whole LP vertex even when the answer is negative.
-/
namespace Twin.Gap
open Line Series

structure Target (s : Spec) (P : Prop) (M : Net) (w C z : ℕ) (y : M.Id → ℝ) : Prop where
  format : M.format w s
  word : (M.splitLine w).Word s
  path : (M.splitLine w).Window s (fun p => (M.splitLine w).Fits p C) z P
  optional : (M.emit w).TwoBills s false C ((M.splitLine w).budget s z) P
  forced : ((M.emit w).expand s).TwoBills s true (C+s.b)
    (((M.splitLine w).pad s).budget s (z + guardValue M.Id s)) P
  coordinates : ∀ i, y i = 0 ∨ y i = (s.a:ℝ) ∨ y i = (s.b:ℝ)
  fractional : ∃ i, (M.splitLine w).size i = s.b ∧ y i = (s.a:ℝ)
  optimum : (M.splitLine w).opt s ((M.splitLine w).LP C) z y
  compulsory : ((M.splitLine w).pad s).opt s (((M.splitLine w).pad s).forcedLP (C+s.b))
    (z + guardValue M.Id s) (fill s y)

theorem Target.equivalences {s : Spec} {P : Prop} {M : Net} {w C z : ℕ} {y}
    (a : Target s P M w C z y) :
    let L := M.splitLine w
    let W := M.emit w
    (P ↔ L.PathYes s C z) ∧
    (P ↔ W.CacheYes s false C (L.budget s z)) ∧
    (P ↔ (W.expand s).CacheYes s true (C+s.b)
      ((L.pad s).budget s (z+guardValue M.Id s))) :=
  ⟨a.path.path,a.optional.iff,a.forced.iff⟩

namespace Branch
variable {n k r : ℕ} {s : Spec} {T : ℕ} {N : Net} {R Q : N.Pick}
variable (F : ℕ → Graph n) (u : Panel s k (least s) T N R Q)

theorem allowance (s : Spec) (r : ℕ) (N : Net) (R : N.Pick) (hk : 2 ≤ k) :
    2 * least s ≤ ceiling s F k r N R := by
  have b := (Gap.bound s).trans (min_le_right _ _)
  have e : least s ≤ s.h*s.cb := b.trans (Nat.le_mul_of_pos_left s.cb s.h_pos)
  unfold ceiling Z score
  exact (Nat.mul_le_mul hk (e.trans (Nat.le_add_right _ _))).trans (Nat.le_add_left _ _)

def Total (s : Spec) (P : Prop) (k r : ℕ) (N : Net) (T : ℕ) (R : N.Pick)
    (h : k*s.m ≤ Wrap.slots n k) : Prop :=
  let y := Sum.elim ((N.splitLine 2).units R) (point s (sides F k) k r h)
  Target s P (graph s F k r N T) (width n k) (k*s.L) (ceiling s F k r N R) y ∧
    (graph s F k r N T).count ≤ N.count + Chain.nJobs s (Wrap.slots n k) r

include u

theorem total {P : Prop} (hk : 2 ≤ k) (hr : 0 < r) (h : k*s.m ≤ Wrap.slots n k)
    (a : P ↔ Has s F k r) : Total F s P k r N T R h := by
  have q : (line s F k r N T).Window s (fun p => (line s F k r N T).Fits p (k*s.L))
      (ceiling s F k r N R) P := by
    refine ⟨allowance F s r N R hk,fallback_value F r u hk hr,
      fun j => affirmative F r u hk hr (a.mp j),?_,?_⟩
    · intro p b
      rcases alternative F r u hk hr p b with g|⟨g,_⟩ <;> omega
    · intro j p b
      exact (alternative F r u hk hr p b).resolve_right (fun t => j (a.mpr t.2))
  have o := ordered F r u
  have v := vertex F r u h hr
  refine ⟨⟨o.format,o.word,q,?_,?_,?_,?_,v,o.word.opt_pad v⟩,?_⟩
  · rw [o.emit_eq]
    exact q.two o.word _
  · rw [o.emit_eq]
    exact q.padded o.word _
  · rintro (i|j)
    · change (if R i then ((N.job i).d:ℝ) else 0) = 0 ∨ _ ∨ _
      by_cases e : R i = true
      · right
        change (N.splitLine 2).units R i = (s.a:ℝ) ∨ (N.splitLine 2).units R i = (s.b:ℝ)
        simp only [units,e,↓reduceIte,Net.splitLine]
        exact (u.order.sizes i).imp (congrArg Nat.cast) (congrArg Nat.cast)
      exact Or.inl (if_neg e)
    · change point s (sides F k) k r h j = 0 ∨
        point s (sides F k) k r h j = (s.a:ℝ) ∨ _
      unfold point Net.ticket
      split_ifs <;> simp
  · obtain ⟨i,b,e⟩ := fractional s (sides F k) k r h (by omega)
    exact ⟨Sum.inr i,b,e⟩
  · unfold graph Net.splice
    rw [Net.count_plus]
    exact Nat.add_le_add_left (job_bound s (sides F k) k r (by unfold Wrap.slots; omega)) _

end Branch
end Twin.Gap
