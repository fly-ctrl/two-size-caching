import Twin.RaysRehouse

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Switch
open Mix
variable {s : Spec} {n C : ℕ} {V W F : Row n} {M : Finset (Fin n)}
    {a b : Fin n} (z : Switch s M V W a b) (t : ℕ)

include z

theorem difference :
    (∑ i, s.time ((Mix.last s M t).task i).d * W i) + change s*s.L =
    ∑ i, s.time ((Mix.last s M t).task i).d * V i := by
  let D (i) := s.time ((Mix.last s M t).task i).d
  have q (i) : D i*V i+(if i=a then min s.x s.y*s.L else 0) =
      D i*W i+(if i=b then max s.x s.y*s.L else 0) := by
    have ne : a≠b := by have := z.left;have := z.right;omega
    by_cases g : i=a
    · subst i
      simp only [D,ne,↓reduceIte,z.low,z.va,z.wa]
      ring
    by_cases h : i=b
    · subst i
      simp only [D,g,↓reduceIte,z.high,z.vb,z.wb]
      ring
    simp [z.fixed i g h,g,h]
  have g := sum_congr (s₁:=univ) rfl (fun i _ => q i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,D] at g
  rw [change,Nat.sub_mul]
  have k := Nat.mul_le_mul_right s.L (show min s.x s.y ≤ max s.x s.y by omega)
  omega

theorem value (co : Nat.Coprime s.a s.b) (h : Debit s M V F 0)
    (c : banded s C V) (d : banded s C W) :
    ((net s M t).gain s (play s M V W F t) + change s)*s.scale = (s.x+s.y)*C := by
  have g := Finset.sum_congr (s₁:=univ) rfl (fun i _ => h.turn t c i)
  simp only [sum_add_distrib,← mul_sum,h.sum,c.1,zero_add,one_mul] at g
  have k := Nat.gcd_mul_lcm s.a s.b
  rw [show s.a.gcd s.b=1 from co,one_mul] at k
  have e : s.L=s.scale := k
  have A := (h.first c t).pay (size_first s M t)
  have B := (last_supply d M t).pay (size_last s M t)
  have u : (back s n t).gain s (fun _ => true)=s.ca := by
    change (∑ _i : Unit, s.fee s.a)=_
    simp
  have j := Block.combined (Mix.first s M t).net (Mix.last s M t).net s
      (Copy.get _ (V-F)) (Copy.get _ W)
  have l := Block.combined ((Mix.first s M t).net.plus (Mix.last s M t).net)
    (back s n t) s (Sum.elim (Copy.get _ (V-F)) (Copy.get _ W)) (fun _ => true)
  refine (congrArg (fun v => (v+change s)*s.scale) l).trans ?_
  rw [j,u,← g,← A,← z.difference,← B,e]
  unfold Spec.x Spec.scale
  ring

end Switch

end

end Twin.Rays
