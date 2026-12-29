import Twin.MistBorrow

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

open Pier
variable {A : Capsule.Board} {s : Spec} {w T C : ℕ} {x : Vector A.N}
    (h : A.N.Good s w 0 T)

theorem cut_le {I} [Fintype I] {V : Views I} {f : I → ℝ}
    (m : V.raw.LP C f) (z : ℕ) : (∑ i, if V.holds z i then f i else 0) ≤ C := by
  by_cases d : V.cut z=0
  · have e (i : I) : ¬V.holds z i := by
      rw [←V.epoch]
      simp [Views.straddles,d]
    simp [e]
  apply le_trans _ (m.2 (V.cut z-1))
  apply sum_le_sum
  intro i _
  have e : V.holds z i ↔ V.raw.active (V.cut z-1) i := by
    rw [← V.epoch]
    unfold Views.straddles Line.active
    omega
  simp only [e,le_refl]

include h in
theorem read (m : (A.print s w).raw.LP C x) : (A.N.splitLine w).LP C x := by
  apply h.lp.mpr
  refine ⟨m.1,?_⟩
  intro t r
  apply le_trans _ (cut_le m (5*(t*(w+1)+min r w)+4))
  apply sum_le_sum
  intro i _
  have f := (h.cols i).1
  have g := (h.cols i).2
  have e : (A.print s w).holds (5*(t*(w+1)+min r w)+4) i ↔
        Net.visible (A.N.job i) t r := by
    have l := Capsule.Board.radix_le (k:=(A.N.job i).l) (q:=t) f (min_le_right r w)
    have v := Capsule.Board.radix_le (k:=(A.N.job i).r) (q:=t) g (min_le_right r w)
    unfold Views.holds
    simp only [Capsule.Board.print,Capsule.Board.hi,Capsule.Board.lo,Net.visible]
    split <;> omega
  simp only [e,le_refl]

include h in
theorem value {Z} (q : s.scale*Z=T*C) (p : Saturated A.N x C 0 T) :
    (A.print s w).raw.profit s x = Z := by
  change (A.N.splitLine w).profit s x = Z
  apply mul_left_cancel₀ (show (s.scale:ℝ)≠0 from (Nat.cast_pos.mpr s.scale_pos).ne')
  rw [h.lp_area]
  calc
    _ = ∑ _ ∈ range T, (C:ℝ) :=
      sum_congr rfl fun i e => p.daily i (Nat.zero_le i) (mem_range.mp e)
    _ = _ := by simpa using congrArg (Nat.cast : ℕ → ℝ) q.symm

end
end Twin.Mist
