import Twin.RaysFourth

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Mix
variable {V W : Row n} {M : Finset (Fin n)} {i j : Fin n}
    (z : Switch s M V W i j) (t : ℕ)

variable (h : Half s V M i j) (c : banded s C V)

include h in
theorem turn (v) :
    s.time ((Mix.first s M t).task v).d * (V-hole s j) v +
    s.time ((Mix.last s M t).task v).d * V v + s.y*hole s j v = (s.x+s.y)*V v := by
  by_cases r : v∈M
  · have k : v≠j := fun e => h.late (e ▸ r)
    simp [Mix.first,Mix.last,r,hole,k,add_mul]
  simp only [Mix.first,Mix.last,r,↓reduceIte,Spec.time_a,Spec.time_b,Pi.sub_apply]
  rw [add_right_comm,← mul_add,Nat.sub_add_cancel (fits h v),add_mul,add_comm]

include z h c in
theorem value (co : Nat.Coprime s.a s.b) (d : banded s C W) (x : D+s.ca=change s+s.cb) :
    ((net s M t).gain s (Switch.play s M V W (hole s j) t)+D)*s.scale = (s.x+s.y)*C := by
  have g := Finset.sum_congr (s₁:=univ) rfl (fun v _ => turn t h v)
  have q : ∑ v,hole s j v=s.b := by simp [hole]
  simp only [sum_add_distrib,← mul_sum,q,c.1] at g
  have k := Nat.gcd_mul_lcm s.a s.b
  rw [show s.a.gcd s.b=1 from co,one_mul] at k
  have e : s.L=s.scale := k
  have A := (supply t h c).pay (size_first s M t)
  have B := (last_supply d M t).pay (size_last s M t)
  have u : (Mix.back s n t).gain s (fun _ => true)=s.ca := by
    change (∑ _i : Unit, s.fee s.a)=_
    simp
  have y := Block.combined (Mix.first s M t).net (Mix.last s M t).net s
      (Copy.get _ (V-hole s j)) (Copy.get _ W)
  have l := Block.combined ((Mix.first s M t).net.plus (Mix.last s M t).net)
    (Mix.back s n t) s (Sum.elim (Copy.get _ (V-hole s j)) (Copy.get _ W)) (fun _ => true)
  refine (congrArg (fun v => (v+D)*s.scale) l).trans ?_
  rw [y,u,add_assoc,add_comm s.ca,x,← g,← A,← z.difference,← B,e]
  unfold Spec.y Spec.scale
  ring

end Border

end

end Twin.Rays
