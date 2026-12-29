import Twin.RaysMove

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

variable {c : Bool}

theorem orderA {i j : Fin (2*s.m)} (l : i.val<j.val)
    (x : Sum.inl i≠G.skip c) : G.busy c (.inl i)+s.a≤G.busy c (.inl j) := by
  by_cases e : i.val<G.i
  · by_cases f : j.val<G.i
    · simp only [busy,Sum.elim_inl,if_pos e,if_pos f]
      exact next l
    have h := G.first_end (c:=c) e
    simp only [busy,Sum.elim_inl,if_neg f,if_pos e] at h ⊢
    omega
  have u := G.safe (le_of_not_gt e) x
  have f : ¬j.val<G.i := by omega
  simp only [busy,Sum.elim_inl,if_neg e,if_neg f,add_assoc]
  exact Nat.add_le_add_left (next (by omega)) _

theorem orderB {i j : Fin (big s v)} (l : i.val<j.val) :
    G.busy c (.inr i)+s.b≤G.busy c (.inr j) := by
  have := next (d:=s.b) l
  by_cases e : i.val<G.j
  · by_cases f : j.val<G.j
    · simp only [busy,Sum.elim_inr,if_pos e,if_pos f]
      omega
    have h := G.earlier_end (c:=c) e
    simp only [busy,Sum.elim_inr,if_neg f,if_pos e] at h ⊢
    omega
  have f : ¬j.val<G.j := by omega
  simp only [busy,Sum.elim_inr,if_neg e,if_neg f]
  omega

theorem diff_size {i : Fin (2*s.m)} {j : Fin (big s v)}
    (x : Sum.inl i≠G.skip c) (y : Sum.inr j≠G.skip c) :
    Apart (G.busy c (.inl i)) s.a (G.busy c (.inr j)) s.b := by
  by_cases f : i.val<G.i
  · refine .inl ((G.first_end f).trans ?_)
    simp only [busy,Sum.elim_inr];split <;> omega
  by_cases d : j.val<G.j
  · refine .inr ((G.earlier_end d).trans ?_)
    simp only [busy,Sum.elim_inl,if_neg f]
    exact Nat.le_add_right _ _
  refine .inl ((G.last_end (le_of_not_gt f) x).trans ?_)
  simp only [busy,Sum.elim_inr,if_neg d]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (G.safeB (le_of_not_gt d) y)) _

theorem separate {i j : Ix s v} (x : i≠G.skip c) (y : j≠G.skip c) (k : i≠j) :
    Apart (G.place c i) (G.path.size i) (G.place c j) (G.path.size j) := by
  simp only [place,if_neg x,if_neg y]
  rcases i with i|i <;> rcases j with j|j
  · have : i.val≠j.val := fun e => k (congrArg Sum.inl (Fin.ext e))
    exact (lt_or_gt_of_ne this).imp (fun a => G.orderA a x) (fun a => G.orderA a y)
  · exact G.diff_size x y
  · exact (G.diff_size y x).symm
  have : i.val≠j.val := fun e => k (congrArg Sum.inr (Fin.ext e))
  exact (lt_or_gt_of_ne this).imp (G.orderB (c:=c)) (G.orderB (c:=c))

end Start.Setup

end

end Twin.Rays
