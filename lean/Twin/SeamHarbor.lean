import Twin.SeamPort

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Pier
variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

def slots (N : Net) : Views N.Id where
  num := N.num
  lo i := 2*((N.job i).l*4+(N.job i).i)+1
  hi i := 2*((N.job i).r*4+(N.job i).j)
  d i := (N.job i).d
  fee _ := 0

def row (N : Net) (T : ℕ) := (slots N).cut (8*T)

theorem prior (h : N.Ordered s 3 T) (i) : (N.splitLine 3).l i<row N T := by
  change (slots N).raw.atTime (i,false)<(slots N).cut (8*T)
  rw [Views.position]
  have := h.bounds i
  have := h.cols i
  change 2*((N.job i).l*4+(N.job i).i)+1≤8*T
  omega

theorem afterward (h : N.Ordered s 3 T) (i) :
    row N T≤(N.splitLine 3).r i ↔ (N.job i).r=T ∧ 0<(N.job i).j := by
  rw [← not_lt]
  change ¬(slots N).raw.atTime (i,true)<(slots N).cut (8*T) ↔ _
  rw [Views.position]
  have := h.bounds i
  have := h.cols i
  change ¬2*((N.job i).r*4+(N.job i).j)≤8*T ↔ _
  omega

theorem previous (h : N.Ordered s 3 T) (q : N.Pick) :
    back (N.splitLine 3) (row N T) ((N.splitLine 3).units q)+(N.stops q T 0:ℝ)
      =(N.level q (T-1):ℝ) := by
  unfold back Net.stops Net.level Net.eval
  rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := h.bounds i
  have e : (N.splitLine 3).size i=(N.job i).d := rfl
  simp only [afterward h,Line.units,e]
  split_ifs <;> first | omega | simp_all

theorem dock (h : Port s N T C p)
    (a : Low (N.splitLine 3) p C (row N T) (s.L+s.a))
    (b : Low (N.splitLine 3) q C (row N T) (2*s.L))
    (g : N.gain s q+Gap.least s=N.gain s p) : Dock s (N.splitLine 3) C (row N T) p q := by
  refine ⟨h.order.word,?_,prior h.order,a,b,g,fun _ i => (h.tight i).1,?_⟩
  · unfold row Views.cut
    exact (card_filter_le _ _).trans (by simp [Line.length])
  intro r e m
  have u := (h.tight (((N.splitLine 3).binary _).mpr e)).2
  rw [h.order.word.binary_profit] at u
  have k := u (Nat.cast_le.mpr m) (T-1) (by have := h.time;omega)
  rw [Net.across_units,← previous h.order] at k
  rw [← k]
  exact add_lt_add_right (Nat.cast_lt.mpr (h.limit r)) _

end
end Twin.Seam

