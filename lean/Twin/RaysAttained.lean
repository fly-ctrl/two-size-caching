import Twin.RaysFourthSource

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

theorem extra (co : Nat.Coprime s.a s.b) (d : s.y<s.x) :
    witness (Make.path G A) s true (cap G s) (U G s) (V G s) (s.b-s.a) (s.b-1) := by
  let m := 2*s.b+1
  let t := premium s true (m+1+1) m
  have q : Alike s t := pay_side (show pays s true from d) (by omega) _
  let B := q.front A
  have c : Nat.Coprime t.a t.b := q.a ▸ q.b ▸ co
  let D := (m+1)*(s.b-s.a)+(m+1+1)*(s.b-1)
  have e : D+t.ca=change t+t.cb := by
    have j : change t=s.b*(m+1+1) := (Axis.raised s true m (by omega)).2
    rw [j]
    change D+(s.a*(m+1)+(m+1+1))=_+(s.b*(m+1)+0)
    have l := congrArg ((m+1)* ·) (Nat.sub_add_cancel s.hab.le)
    have w := congrArg ((m+1+1)* ·) (Nat.sub_add_cancel s.hb)
    unfold D
    nlinarith only [l,w]
  have f := fourth G B c (sale q (show pays s true from d)) e
  obtain ⟨j⟩ := q.word A (formula G)
  have v : Same (Make.path G A) (Make.path G B) := j
  obtain ⟨p,z,k,u⟩ := v.planBack f
  have l := region G A co
  have h := fit (l _ (.self s)).word k
  have x : aim t (U G s) (V G s)=price G B := by
    rw [Make.bill]
    simp only [aim,U,V,Make.small,large,q.h,q.m,q.a]
  have o := Axis.loss l (show pays s true from d) h (m+1+1) m
  rw [x] at o
  have w := lock (D:=m+1) (k:=s.b-s.a) (a:=s.b-1) (by unfold m;omega)
    (Nat.add_left_cancel (o.trans u.symm))
  have y := natural l (show pays s true from d) h
  unfold E K at w
  exact ⟨p,z,k,by omega,by omega⟩

end Border

end

end Twin.Rays
