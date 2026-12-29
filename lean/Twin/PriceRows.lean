import Twin.TailLP

namespace Twin.Calendar
noncomputable section
open Net Finset

variable {T Y C : ℕ}

theorem full_sum {X Q : ℕ → ℝ} (a : Y+Y ≤ T)
    (b : ∀ t, t < Y → X t ≤ (C:ℝ)+Q t)
    (d : ∀ t, t+Y ≤ T → X (t+Y)+Q t ≤ C)
    (z : ∀ t, 0 ≤ Q t) :
    (∑ t ∈ range T, X t) ≤ (T:ℝ)*C := by
  have g (i : ℕ) (h : i < Y) : X i + X (Y+i) ≤ (C:ℝ)+C := by
    have u := b i h
    have p := d i (by omega)
    rw [add_comm i Y] at p
    linarith
  have f (i : ℕ) (h : i < T-(Y+Y)) : X (Y+Y+i) ≤ C := by
    have y := d (Y+i) (by omega)
    rw [show Y+i+Y=Y+Y+i by omega] at y
    exact (le_add_of_nonneg_right (z _)).trans y
  have h := sum_range_add X (Y+Y) (T-(Y+Y))
  rw [Nat.add_sub_of_le a] at h
  rw [h,sum_range_add,← sum_add_distrib]
  have q := sum_le_sum (s:=range Y) (fun i m => g i (mem_range.mp m))
  have r := sum_le_sum (s:=range (T-(Y+Y))) (fun i m => f i (mem_range.mp m))
  apply (add_le_add q r).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub a,Nat.cast_add]
  ring

variable {s : Spec} {N : Net} {n : ℕ}

theorem Aligned.paid_rows (a : Aligned s n T N) (b : s.y+s.y ≤ T)
    {f : (tagged N s n T).Id → ℝ}
    (q : ((tagged N s n T).splitLine (width n)).forcedLP (C+s.b) f)
    {Z : ℕ} (e : s.scale * Z = T*C) :
    ((tagged N s n T).splitLine (width n)).profit s f ≤ Z := by
  have g : (tagged N s n T).Good s (width n) 0 T := cover_good a.good
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.scale from Nat.cast_pos.mpr s.scale_pos)
  rw [g.lp_area]
  apply le_trans _ (le_of_eq (show (T:ℝ)*C=(s.scale:ℝ)*Z from by
    simpa using congrArg (Nat.cast : ℕ → ℝ) e.symm))
  apply full_sum (Q:=fun t => weight (tagged N s n T) f (n+1) t true) b
  · exact fun _ h => a.tail_enter q (by omega)
  · exact fun _ h => a.tail_leave q h
  intro t
  apply sum_nonneg
  intro i _
  split
  · exact (q.1 i).1
  exact le_rfl

end
end Twin.Calendar
