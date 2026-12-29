import Twin.SeamFirst

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Twin.Mist
variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}
variable {I : Type} [Fintype I]

def front (M : Line I) (d : ℕ) (x : I → ℝ) :=
  ∑ i, if M.l i<d then x i else 0

def back (M : Line I) (d : ℕ) (x : I → ℝ) :=
  ∑ i, if d≤M.r i then x i else 0

theorem input_level (p : chosen s F) :
    front (body s F).path (split s F) ((body s F).path.units p)=
      ((unitNet s F).starts p 0 1:ℝ) := by
  rw [front,Net.starts,Net.eval,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  simp only [before]
  cases h : p i <;> simp [Line.units,h]
  rfl

theorem initial_level (a : begins F) (s : Spec) :
    front (body s F).path (split s F) (vector s F)=((s.L+s.a:ℕ):ℝ) := by
  rw [← one_level s a,front,incoming]
  apply sum_congr rfl
  intro i _
  simp only [before]

theorem front_cost (a : begins F) {e : (unitNet s F).Id × Bool}
    (g : (body s F).path.atTime e<split s F) :
    (body s F).path.serveFrac (vector s F) e ≤ ((s.L+s.a:ℕ):ℝ) := by
  have b := (tiles s a 0).box
  apply le_trans (borrow (body s F |>.good 0) b e)
  rw [← one_level s a,amount,incoming]
  apply sum_le_sum
  intro i _
  have q : 0≤vector s F i := (b.box i).1
  have z := narrow g
  split
  next u =>
    have k := u.1.trans z
    have e' := Capsule.Board.radix_le (k:=((unitNet s F).job i).l) (q:=0)
      ((readable s F).cols i).1 (show 1≤Cols v+3 by omega)
    rw [zero_mul,zero_add] at e'
    have p : ((unitNet s F).job i).l=0 ∧ ((unitNet s F).job i).i≤1 :=
      ((e'.mp k).resolve_left (Nat.not_lt_zero _))
    rw [if_pos p]
    exact le_rfl
  split
  · exact q
  exact le_rfl

end
end Twin.Seam
