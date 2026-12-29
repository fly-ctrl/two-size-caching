import Twin.RaysList

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

open Capsule.CNF Make
variable (G : Source v) (A : Start.Setup s (2*CNF.mass G))

theorem certain (co : Nat.Coprime s.a s.b) (d : pays s r) (p)
    (a : (Make.path G A).Fits p (cap G s)) :
    let e := E (Make.path G A) s (U G s) (V G s) p
    let k := K (Make.path G A) s r (U G s) (V G s) p
    frontier s r e k ∨ ∃ x,sat G x := by
  have w := region G A co
  have o := (w _ (.self s)).word
  have g := natural w d a
  have e : s.L=s.a*s.b := by
    have z := Nat.gcd_mul_lcm s.a s.b
    rw [show s.a.gcd s.b=1 from co,one_mul] at z
    exact z
  dsimp only
  by_cases m : s.a ≤ E (Make.path G A) s (U G s) (V G s) p ∧
      K (Make.path G A) s r (U G s) (V G s) p>0
  · left
    cases r <;> simp only [frontier,↓reduceIte,Bool.false_eq_true] <;> omega
  cases r
  · have j : s.x<s.y := d
    simp only [frontier,Bool.false_eq_true,↓reduceIte]
    apply or_iff_not_imp_left.mpr
    intro t
    apply recoverAll G A co d p a (by omega)
    rw [within,e,if_neg j.not_gt,mul_comm s.a]
    exact Nat.mul_lt_mul_of_pos_left (by omega) s.hb
  have j : s.y<s.x := d
  let l := K (Make.path G A) s true (U G s) (V G s) p
  have u : number (Make.path G A) s.a p≤U G s := g.2
  have f : l=0 → E (Make.path G A) s (U G s) (V G s) p=0 ∨
      s.b≤E (Make.path G A) s (U G s) (V G s) p := by
    intro e
    have t := residue (d:=0) o g.1 u (by change s.b∣l+0;rw [e,add_zero];exact dvd_zero _)
    rw [mul_zero,add_zero] at t
    exact (Nat.eq_zero_or_pos _).imp_right fun x => Nat.le_of_dvd x t
  have q := residual o g.1 u (by have := s.ha;omega)
  have := s.hab
  have := s.ha
  simp only [frontier,↓reduceIte]
  apply or_iff_not_imp_left.mpr
  intro t
  unfold l at *
  have : K (Make.path G A) s true (U G s) (V G s) p+1<s.b := by omega
  apply recoverAll G A co d p a (by omega)
  rw [within,e,if_pos j]
  rw [Axis.high,if_pos rfl,← Nat.mul_succ]
  exact Nat.mul_lt_mul_of_pos_left this s.ha

end Border

end

end Twin.Rays
