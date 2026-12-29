import Twin.RaysTotal

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Capsule.Mix Turn
variable {M : Finset (Fin n)} {t : ℕ} {p : (net s M t).Pick}

theorem apart {a u v : ℕ} (p : a∣u) (q : a∣v) (g : u<v) : u+a≤v := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt g) (Nat.dvd_sub q p)
  omega

theorem shorter (ne : s.x≠s.y) (q : s.L∣C)
    (d : within s (C-center s M t p)) :
    if s.y<s.x then (C-center s M t p)+2*s.a≤s.L
    else (C-center s M t p)+s.b≤s.L := by
  have u := core s M t p ne
  have a : s.a∣s.L := Nat.dvd_lcm_left s.a s.b
  have b : s.b∣s.L := Nat.dvd_lcm_right s.a s.b
  unfold within at d
  split at d
  next h =>
    rw [if_neg h.not_gt] at u
    have l := Nat.dvd_sub (dvd_trans a q) (show s.a∣center s M t p by rw [u];exact Turn.aligned ..)
    rw [if_pos h]
    have := apart (dvd_add l (dvd_refl _)) a d
    omega
  next h =>
    rw [if_pos (by omega)] at u
    have l := Nat.dvd_sub (dvd_trans b q) (show s.b∣center s M t p by rw [u];exact Turn.aligned ..)
    rw [if_neg h]
    exact apart l b d

theorem prefixGap {S Z H F J T R : ℕ} (d : s.a∣Z) (g : s.a∣T) (l : s.a∣s.L)
    (e : F+J<s.a) (z : Z≤S+(if s.y<s.x then F else H))
    (v : R≤Z+s.a+(if s.y<s.x then H else F))
    (m : if s.y<s.x then H+2*s.a≤s.L else H+s.b≤s.L)
    (w : S≤T) : R+J<T+s.L := by
  split at m
  next h =>
    rw [if_pos h] at z v
    by_cases u : T<Z
    · have := apart g d u;omega
    omega
  next h =>
    rw [if_neg h] at z v
    have a : Z+s.a<T+s.L := by have := s.hab;omega
    have := apart (dvd_add d (dvd_refl _)) (dvd_add g l) a
    omega

end Border

end

end Twin.Rays
