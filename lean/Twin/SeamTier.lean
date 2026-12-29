import Twin.SeamBlend

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

structure Tier (s : Spec) (i j : ℕ) : Prop where
  sum : s.a*i+s.b*j+Gap.gapUnit s=2*s.L
  cost : s.a*i+s.b*j<2*s.L
  first : s.L+s.a≤s.a*i

theorem tiers (s : Spec) : ∃ i j,Tier s i j := by
  obtain ⟨E,⟨i,j,g⟩,f,_,u⟩ := Gap.quota s
  have l : 0<i := by
    by_contra! z
    have t : i=0 := by omega
    rw [t,mul_zero,zero_add] at g
    have d : s.b∣Gap.gapUnit s := by
      have := Nat.dvd_sub (show s.b∣s.L from Nat.dvd_lcm_right _ _)
        (show s.b∣E from g ▸ dvd_mul_right ..)
      rwa [← f,Nat.add_sub_cancel_left] at this
    have v : Gap.gapUnit s≤s.a := Nat.le_of_dvd s.ha (Nat.gcd_dvd_left ..)
    have := Nat.le_of_dvd (show 0<Gap.gapUnit s by omega) d
    have := s.hab
    omega
  refine ⟨s.m+i,j,?_⟩
  have := Nat.le_mul_of_pos_right s.a l
  constructor <;> rw [mul_add,s.a_mul_m] <;> omega

theorem Tier.low (a : Tier s i j) : i≤2*s.m ∧ j≤2*s.h := by
  have := a.cost
  refine ⟨Nat.le_of_mul_le_mul_left ?_ s.ha,Nat.le_of_mul_le_mul_left ?_ s.hb⟩
  · rw [mul_left_comm s.a,s.a_mul_m]
    omega
  rw [mul_left_comm s.b,s.b_mul_h]
  omega

theorem Tier.enough (a : Tier s i j) : s.L+s.a≤2*s.L := by
  have := a.first
  have := a.cost
  omega

theorem tier_pool (b : Tier s i j) (w : s.L∣W) (e : 2*s.L≤W)
    (c : 2*s.m≤U) (d : 2*s.h≤V)
    (f : s.a*U+s.b*V+Gap.gapUnit s≤W) :
    ∃ x y,Pool s W (2*s.L) i j U V x y := by
  have g := b.sum
  have k := b.first
  have r := Nat.mul_le_mul_left s.a (b.low.1.trans c)
  have m := Nat.mul_le_mul_left s.b (b.low.2.trans d)
  refine splitPool w (dvd_mul_left ..) e b.cost.le ?_ (b.low.1.trans c) (b.low.2.trans d)
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

end
end Twin.Seam

