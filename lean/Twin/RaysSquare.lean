import Twin.RaysSize

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
namespace Make
variable {s : Spec} {v : ℕ} (G : Source v)

open Start.Setup

def quadratic (s : Spec) :=
  let p := s.h*(s.m+s.h)+s.m+2*s.h
  16*s.m+29*s.h+210*s.a*p

theorem square (s : Spec) : jobsAt G s ≤ quadratic s*(mass G)^2 := by
  let r := mass G
  let p := s.h*(s.m+s.h)+s.m+2*s.h
  have h : 1≤r := by unfold r mass;omega
  have e : r≤r^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ h
  have m : 1≤r^2 := h.trans e
  have a : 3*(2*r)+4≤10*r := by omega
  have b : 2*(2*r)+3≤7*r := by omega
  have q : per s (2*r) ≤ 2*(7*r)*p := by
    unfold per
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
  have l : 3*(2*r+2*G.length+1)≤15*r := by unfold r mass;omega
  rw [jobsAt,num,big,jobs,times]
  have t : 3*((2*r+2*G.length+1)*s.a)≤15*r*s.a := by
    rw [← mul_assoc];exact Nat.mul_le_mul_right _ l
  calc
    _ ≤ 2*s.m*r^2+8*r^2*s.h+
        (2*s.h*(10*r^2)+2*s.m*(7*r^2)+15*r*s.a*(2*(7*r)*p)+s.h*r^2) := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ m)
        (Nat.mul_le_mul_right _ ?_)) (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul t q))
          (Nat.le_mul_of_pos_right _ m))
      · change 3*(2*r)+2≤_
        omega
      · exact Nat.mul_le_mul_left _ (by change 3*(2*r)+4≤_;omega)
      exact Nat.mul_le_mul_left _ (by change 2*(2*r)+3≤_;omega)
    _ = quadratic s*(mass G)^2 := by unfold quadratic p r;ring

end Make

end

end Twin.Rays
