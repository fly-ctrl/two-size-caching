import Twin.TempLP

namespace Twin.Calendar
noncomputable section
open Net Finset
variable {N K : Net} {s : Spec} {n T C r t : ℕ}

def weight (K : Net) (f : K.Id → ℝ) (r t : ℕ) (z : Bool) :=
  ∑ i, if (K.job i).l=t ∧ (K.job i).i=10*r+bit z then f i else 0

namespace Aligned
variable (a : Aligned s n T N) {f : (tagged N s n T).Id → ℝ}
    (q : ((tagged N s n T).splitLine (width n)).forcedLP (C+s.b) f)
include a

theorem weight_eq (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T) (z : Bool) :
    weight (tagged N s n T) f r t z = f (idx s (mode N s) N l h u z) := by
  unfold weight
  erw [sum_eq_single (idx s (mode N s) N l h u z)]
  · simp only [tagged,idx_job,tagJob,and_self,↓reduceIte]
  · intro i _ ne
    exact if_neg fun e => ne (idx_unique a.street l h u z i e.2 e.1)
  · intro g; exact (g (mem_univ _)).elim

include q

theorem gate_new (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T) :
    (tagged N s n T).amount f t (10*r+6) ≤ C := by
  apply amount_start (cover_good a.good) q (idx s _ _ l h u true)
  · rw [idx_job]; rfl
  · rw [idx_job]; rfl
  · rw [idx_job]; rfl
  exact fun i => Or.inl (no_end (way a.street) r i)

theorem gate_end (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T)
    (g : ordinary (mode N s) r (t+s.y)) :
    (tagged N s n T).amount f (t+s.y) (10*r+7) ≤ C + weight (tagged N s n T) f r t false := by
  rw [a.weight_eq l h u]
  apply amount_end (cover_good a.good) q
  · rw [idx_job]; rfl
  · rw [idx_job]; simp [tagJob,old_plain g]
  · rw [idx_job]; rfl
  exact fun i e d => first_end l h u g i e d a.street

theorem tail_enter (u : t+s.y ≤ T) :
    (tagged N s n T).across f t ≤ C + weight (tagged N s n T) f (n+1) t true := by
  apply le_trans _ (add_le_add_left (a.gate_new q (r:=n+1) (by omega) le_rfl u) _)
  rw [across,amount,weight,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have v := (q.1 i).1
  have k : Way s n (mode N s) ((tagged N s n T).job i) := way a.street i
  have p := ((cover_good (m:=mode N s) a.good).bounds i).2.1
  have h : 0 < ((tagged N s n T).job i).d := s.pos ((cover_good a.good).sizes i)
  have d := Nat.le_of_add_right_le (last_new k p (mode_tail s a.street t))
  unfold live atHead cut at d
  split_ifs at d ⊢ <;> first | omega | linarith

theorem tail_leave (u : t+s.y ≤ T) :
    (tagged N s n T).across f (t+s.y) + weight (tagged N s n T) f (n+1) t true ≤ C := by
  have b := a.gate_end q (r:=n+1) (by omega) le_rfl u (mode_tail s a.street _)
  apply le_of_add_le_add_right
  apply le_trans _ b
  rw [across,weight,weight,amount,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have g : Way s n (mode N s) ((tagged N s n T).job i) := way a.street i
  have p := ((cover_good (m:=mode N s) a.good).bounds i).2.1
  have h : 0 < ((tagged N s n T).job i).d := s.pos ((cover_good a.good).sizes i)
  have d := last_old g p (mode_tail s a.street (t+s.y))
  have v := (q.1 i).1
  unfold live atHead cut at d
  split_ifs at d ⊢ <;> first | omega | linarith

end Aligned
end
end Twin.Calendar
