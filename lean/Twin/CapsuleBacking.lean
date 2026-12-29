import Twin.CapsuleCopies

namespace Twin.Capsule
open Finset Row

theorem bands {n : ℕ} (V : Row n) {i j : Fin n} (h : i<j) :
    pre V i.val + V i ≤ pre V j.val := by
  rw [← pre_step]
  exact increasing _ h

def banded {n} (s : Spec) (C : ℕ) (V : Row n) :=
  (∑ i, V i)=C ∧ ∀ i, V i=s.L ∨ V i=2*s.L

theorem banded.divides {s d C n} {V : Row n} (h : banded s C V) (hd : s.size d) (r : ℕ) :
    d ∣ pre V r := by
  have f : d ∣ s.L := by
    rcases hd with rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_lcm_right _ _
  apply pre_dvd
  intro v
  rcases h.2 v with t|t
  · exact t.symm ▸ f
  rw [t]
  exact dvd_mul_of_dvd_right f _

namespace Copy
variable {n C : ℕ} {s : Spec} {B : Bundle n} {V D : Row n}

theorem Supply.spaced (h : Supply B D) (a : ∀ v, D v ≤ V v) (i j : Ix B)
    (g : i.1 < j.1) : location B D V i + (B.task i.1).d ≤ location B D V j := by
  have x := (h.range V i).2
  have y := (h.range V j).1
  exact x.trans ((Nat.add_le_add_left (a i.1) _).trans ((bands V g).trans y))

theorem Supply.seated (h : Supply B D) (a : ∀ v, D v≤V v) (g : banded s C V)
    (sizes : ∀ v,s.size (B.task v).d) :
    Stored (group B) C (get B D) (location B D V) := by
  refine ⟨?_,?_,h.respond V⟩
  · intro i
    refine ⟨?_,?_⟩
    · change (B.task i.1).d ∣ pre V i.1.val + _
      apply dvd_add (g.divides (sizes _) _)
      split
      · exact dvd_mul_right _ _
      exact dvd_zero _
    refine (h.range V i).2.trans ((Nat.add_le_add_left (a i.1) _).trans ?_)
    rw [← pre_step]
    exact (pre_le _ _).trans_eq g.1
  intro i j ne x y
  left
  rcases lt_trichotomy i.1 j.1 with z|z|z
  · exact .inl (h.spaced a i j z)
  · obtain ⟨v,i⟩ := i
    obtain ⟨w,j⟩ := j
    change v=w at z
    subst w
    have k : i.val≠j.val := fun e => ne (congrArg (Sigma.mk v) (Fin.ext e))
    change Apart (location _ _ _ _) (B.task v).d (location _ _ _ _) (B.task v).d
    rw [location,location,if_pos x,if_pos y]
    simp only [Apart,add_assoc,add_le_add_iff_left,← Nat.mul_succ]
    rcases lt_or_gt_of_ne k with l|l
    · exact .inl (Nat.mul_le_mul_left _ l)
    exact .inr (Nat.mul_le_mul_left _ l)
  exact .inr (h.spaced a j i z)

theorem Supply.pay (h : Supply B D) (q : ∀ v,s.size (B.task v).d) :
    (B.net.gain s (get B D))*s.scale=∑ v, s.time (B.task v).d*D v := by
  refine (congrArg (fun t => t * s.scale) (B.eval_net (get B D) (fun e => s.fee e.d))).trans ?_
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show D i=(B.task i).d *B.chosen (get B D) i from congrFun h.selected.symm i]
  rw [mul_right_comm,mul_comm (s.fee _),s.unit_price (q i)]
  ring
end Copy

end Twin.Capsule
