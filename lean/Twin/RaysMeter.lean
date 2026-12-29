import Twin.RaysSplice

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

def meter (s : Spec) (r : Bool) (n : ℕ) :=
  premium s r (high r s.a s.b) (n+s.L)

theorem shared (p : pays s r) (n) : Alike s (meter s r n) :=
  pay_side p (high_positive _ _ s.ha s.hb r) _

theorem rates (s : Spec) (r : Bool) (n) :
    base (meter s r n)=(n+s.L+1)*s.scale ∧ change (meter s r n)=s.scale := by
  have l : 0<high r s.a s.b := high_positive _ _ s.ha s.hb r
  obtain ⟨a,b⟩ := raised s r (n+s.L) l
  constructor
  · unfold base meter
    cases r
    · rw [min_eq_left (show (premium s false _ _).x < (premium s false _ _).y from a).le]
      simp [Spec.x,Spec.scale]
      ring
    rw [min_eq_right (show (premium s true _ _).y < (premium s true _ _).x from a).le]
    simp [Spec.y,Spec.scale]
    ring
  exact b.trans (by cases r <;> simp [minimum,low,Axis.high,Spec.scale,mul_comm])

theorem meterCost (s : Spec) (r : Bool) (n E M) :
    cost (meter s r n) E M=((n+s.L+1)*E+M)*s.scale := by
  rw [cost,(rates s r n).1,(rates s r n).2]
  ring

theorem safety (p : pays s r) (l : e<s.a) (z : within s f) (n) :
    Safe (meter s r n) (((n+s.L+1)*e+f)*s.scale) n := by
  have u : f<s.L := by unfold within at z;split at z <;> omega
  constructor
  · rw [small,(rates s r n).1]
    change _<(n+s.L+1)*s.scale*s.a
    rw [mul_right_comm _ s.scale s.a]
    apply Nat.mul_lt_mul_of_pos_right _ s.scale_pos
    have q := Nat.mul_le_mul_left (n+s.L+1) l
    rw [Nat.mul_succ] at q
    omega
  intro i j k a
  rw [meterCost] at a
  have h := Nat.eq_of_mul_eq_mul_right s.scale_pos a
  have g : e=i := by
    rcases lt_trichotomy e i with v|v|v
    · have := Nat.mul_le_mul_left (n+s.L+1) v
      rw [Nat.mul_succ] at this
      omega
    · exact v
    have := Nat.mul_le_mul_left (n+s.L+1) v
    rw [Nat.mul_succ] at this
    omega
  subst i
  rw [← Nat.add_left_cancel h]
  have q := shared p n
  unfold within at z ⊢
  rw [← q.basic,← q.a]
  have := q.ba
  have := q.ab
  split <;> split at z <;> omega

end Border

end

end Twin.Rays
