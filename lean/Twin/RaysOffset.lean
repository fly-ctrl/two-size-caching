import Twin.RaysPareto

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Mix
variable {V W : Row n} {M : Finset (Fin n)} {i j : Fin n}
    (z : Switch s M V W i j) (t : ℕ)

def hole (s : Spec) (j : Fin n) : Row n := fun v => if v=j then s.b else 0

structure Half (s : Spec) (V : Row n) (M : Finset (Fin n)) (i j : Fin n) : Prop where
  early : i∈M
  late : j∉M
  a : i.val=0
  b : j.val=1
  va : V i=s.L
  vb : V j=2*s.L
  half : ∀ v,v∈M → V v=s.L

variable (h : Half s V M i j) (c : banded s C V)

include h in
theorem fits (v) : hole s j v≤V v := by
  rw [hole]
  split
  next w => rw [w,h.vb];have := s.b_le;omega
  exact Nat.zero_le _

include h c in
theorem supply : Copy.Supply (Mix.first s M t) (V-hole s j) := by
  have u := s.a_le
  have l := s.b_le
  have p : s.a*(2*s.m-1)+s.a=2*s.L := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := s.m_pos;omega),
        mul_left_comm,s.a_mul_m]
  have q : s.b*(2*s.h)=2*s.L := by rw [mul_left_comm,s.b_mul_h]
  refine ⟨?_,?_,?_,?_⟩
  · intro v;by_cases g : v∈M <;> simp [Mix.first,g,s.ha,s.hb]
  · intro v
    have w : s.L∣V v := by rcases c.2 v with a|a <;> simp [a]
    by_cases g : v∈M
    · have k : v≠j := fun e => h.late (e ▸ g)
      simp only [Mix.first,Pi.sub_apply,hole,g,k,↓reduceIte,Nat.sub_zero]
      exact dvd_trans (Nat.dvd_lcm_left ..) w
    simp only [Mix.first,Pi.sub_apply,hole,g,↓reduceIte]
    apply Nat.dvd_sub (dvd_trans (Nat.dvd_lcm_right ..) w)
    split <;> simp
  · intro v
    have := c.2 v
    simp only [Mix.first,Pi.sub_apply]
    split
    next g => rw [h.half v g];omega
    omega
  intro v
  have := c.2 v
  simp only [Mix.first,Pi.sub_apply,hole]
  by_cases a : v=j
  · simp only [a,h.late,↓reduceIte,h.vb];omega
  rw [if_neg a]
  split <;> omega

end Border

end

end Twin.Rays
