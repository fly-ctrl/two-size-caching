import Twin.SeamHistory

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

structure Port (s : Spec) (N : Net) (T C : ℕ) (p : N.Pick) : Prop where
  time : 0<T
  order : N.Ordered s 3 T
  spans : ∀ i,(N.job i).r-(N.job i).l ≤ s.time (N.job i).d
  strict : ∀ i,p i≠true → (N.job i).r-(N.job i).l = s.time (N.job i).d
  daily : ∀ t,t<T → N.level p t=C
  limit : ∀ r,N.stops r T 0<2*s.L

/-- Account for shorter common fillers at the price of an upper box. -/
theorem Port.charge (h : Port s N T C p) {x : N.Id → ℝ} (b : (N.splitLine 3).box x) :
    let L := N.splitLine 3
    (s.scale:ℝ) * L.profit s x + (∑ t ∈ range T, N.across (L.units p) t) ≤
      (s.scale:ℝ) * L.profit s (L.units p) + ∑ t ∈ range T, N.across x t := by
  dsimp only
  rw [← h.order.word.gain false 0,← h.order.word.gain false 0,Twin.Board.gain,Twin.Board.gain,
      h.order.sum_load,h.order.sum_load,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let u := (N.job i).r - (N.job i).l
  let d := (N.job i).d
  let z := ((N.splitLine 3).units p) i
  change x i * (s.time d:ℝ) + z * u ≤ z * (s.time d:ℝ) + x i * u
  by_cases l : p i = true
  · have a : z = d := if_pos l
    have g : x i ≤ (d:ℝ) := (b i).2
    have e : (u:ℝ) ≤ s.time d := Nat.cast_le.mpr (h.spans i)
    rw [a]
    linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr e)]
  rw [show u=s.time d from h.strict i l]
  exact le_of_eq (add_comm _ _)

theorem Port.tight (h : Port s N T C p) {x : N.Id → ℝ} (b : (N.splitLine 3).LP C x) :
    (N.splitLine 3).profit s x ≤ (N.splitLine 3).value s p ∧
    (((N.splitLine 3).value s p:ℝ) ≤ (N.splitLine 3).profit s x →
      ∀ t<T,N.across x t=C) := by
  have q := h.charge b.1
  dsimp only at q
  rw [h.order.word.binary_profit] at q
  have e (t) (ht : t ∈ range T) :
      N.across ((N.splitLine 3).units p) t = C := by
    rw [Net.across_units,h.daily _ (mem_range.mp ht)]
  rw [sum_congr rfl e] at q
  have g (t) (_ : t ∈ range T) : N.across x t ≤ C := by
    rw [← h.order.at 3 le_rfl]
    exact (h.order.lp.mp b).2 t 3
  have u := sum_le_sum g
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.scale from Nat.cast_pos.mpr s.scale_pos)
    linarith
  intro l t ht
  apply (sum_eq_sum_iff_of_le g).mp _ t (mem_range.mpr ht)
  have := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ s.scale by positivity)
  linarith

end
end Twin.Seam

