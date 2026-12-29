import Twin.Necessity
import Twin.Panel

namespace Twin.Net
noncomputable section
variable {N : Net} {w T C : ℕ} {s : Spec} {x : N.Id → ℝ}

theorem Ordered.lp (a : N.Ordered s w T) :
    (N.splitLine w).LP C x ↔ (N.splitLine w).box x ∧ ∀ t r, N.amount x t r ≤ C := by
  unfold Line.LP
  apply and_congr_right
  intro b
  exact (a.split_weights (C:=(C:ℝ)) x (fun i => (b i).1) (by positivity)).symm

theorem Ordered.at (a : N.Ordered s w T) (r : ℕ) (h : w ≤ r) (t : ℕ) :
    N.amount x t r = N.across x t := by
  apply Finset.sum_congr rfl
  intro i _
  have e := a.cols i
  have g : visible (N.job i) t r ↔ (N.job i).l ≤ t ∧ t < (N.job i).r := by
    unfold visible
    omega
  simp [g]

theorem Ordered.sum_load (a : N.Ordered s w T) (x : N.Id → ℝ) :
    (∑ t ∈ Finset.range T, N.across x t) =
      ∑ i, x i * (((N.job i).r - (N.job i).l : ℕ):ℝ) := by
  unfold across
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : (Finset.range T).filter (fun t => (N.job i).l ≤ t ∧ t < (N.job i).r) =
      Finset.Ico (N.job i).l (N.job i).r := by
    ext t
    have := a.bounds i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,e,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]

theorem amount_units (N : Net) (w : ℕ) (P : N.Pick) (t r : ℕ) :
    N.amount ((N.splitLine w).units P) t r = (N.load P t r:ℝ) := by
  rw [amount,load,eval,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases e : P i <;> by_cases h : visible (N.job i) t r <;>
    simp [Line.units,splitLine,e,h]

theorem across_units (N : Net) (w : ℕ) (P : N.Pick) (t : ℕ) :
    N.across ((N.splitLine w).units P) t = (N.level P t:ℝ) := by
  rw [across,level,eval,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases e : P i <;> by_cases h : (N.job i).l ≤ t ∧ t < (N.job i).r <;>
    simp [Line.units,splitLine,e,h]

end
end Twin.Net

namespace Twin.Gap.Panel
open Finset
noncomputable section
variable {s : Spec} {k δ T : ℕ} {N : Net} {R F : N.Pick}
variable (a : Panel s k δ T N R F)
include a

theorem safe {p : N.Pick} (h : ∀ t < T, N.level p t ≤ k*s.L) : N.Fits p (k*s.L) := by
  intro t r
  by_cases e : 2 ≤ r
  · by_cases u : t < T
    · apply le_trans _ (h t u)
      apply sum_le_sum
      intro i _
      have g := a.order.cols i
      dsimp only
      split_ifs <;> unfold Net.visible at * <;> omega
    · apply le_trans (b:=(0:ℕ)) _ (Nat.zero_le _)
      apply le_of_eq
      apply Net.eval_zero
      intro i
      have g := a.order.cols i
      have z := a.order.bounds i
      apply if_neg
      unfold Net.visible
      omega
  · by_cases u : 0 < t ∧ t ≤ T
    · apply le_trans _ (h (t-1) (by omega))
      apply sum_le_sum
      intro i _
      have g := a.begin_col i
      dsimp only
      split_ifs <;> unfold Net.visible at * <;> omega
    · apply le_trans (b:=(0:ℕ)) _ (Nat.zero_le _)
      apply le_of_eq
      apply Net.eval_zero
      intro i
      have g := a.begin_col i
      have z := a.order.bounds i
      apply if_neg
      unfold Net.visible
      omega

theorem compare {x : N.Id → ℝ} (b : (N.splitLine 2).box x) :
    let L := N.splitLine 2
    (s.scale:ℝ) * L.profit s x + (∑ t ∈ range T, N.across (L.units R) t) ≤
      (s.scale:ℝ) * L.profit s (L.units R) + ∑ t ∈ range T, N.across x t := by
  dsimp only
  rw [← a.order.word.gain false 0,← a.order.word.gain false 0,Board.gain,Board.gain,
      a.order.sum_load,a.order.sum_load,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let u := (N.job i).r - (N.job i).l
  let d := (N.job i).d
  let z := ((N.splitLine 2).units R) i
  change x i * (s.time d:ℝ) + z * u ≤ z * (s.time d:ℝ) + x i * u
  by_cases l : R i = true
  · have h : z = d := if_pos l
    have g : x i ≤ (d:ℝ) := (b i).2
    have e : (u:ℝ) ≤ s.time d := Nat.cast_le.mpr (a.spans i)
    rw [h]
    linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr e)]
  · rw [show u = s.time d from a.strict i l]
    exact le_of_eq (add_comm _ _)

theorem tight_row {x : N.Id → ℝ} (h : (N.splitLine 2).LP (k*s.L) x) :
    (N.splitLine 2).profit s x ≤ N.gain s R ∧
    ((N.gain s R:ℝ) ≤ (N.splitLine 2).profit s x →
      ∀ t < T, N.across x t = ((k*s.L:ℕ):ℝ)) := by
  have q := a.compare h.1
  dsimp only at q
  rw [a.order.word.binary_profit] at q
  have e (t) (ht : t ∈ range T) :
      N.across ((N.splitLine 2).units R) t = ((k*s.L:ℕ):ℝ) := by
    rw [Net.across_units,a.full _ (mem_range.mp ht)]
  rw [sum_congr rfl e] at q
  have g (t) (_ : t ∈ range T) : N.across x t ≤ ((k*s.L:ℕ):ℝ) := by
    rw [← a.order.at 2 le_rfl]
    exact (a.order.lp.mp h).2 t 2
  change (s.scale:ℝ) * _ + _ ≤ (s.scale:ℝ) * (N.gain s R:ℝ) + _ at q
  have u := sum_le_sum g
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.scale from Nat.cast_pos.mpr s.scale_pos)
    linarith
  · intro l t ht
    apply (sum_eq_sum_iff_of_le g).mp _ t (mem_range.mpr ht)
    have := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ s.scale by positivity)
    linarith

end
end Twin.Gap.Panel
