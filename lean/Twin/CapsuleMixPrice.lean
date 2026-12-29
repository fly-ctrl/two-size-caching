import Twin.CapsuleDebit

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {n C k : ℕ} {s : Spec} {M : Finset (Fin n)} {V F : Row n} (t : ℕ)

theorem size_first (s : Spec) (M : Finset (Fin n)) (t : ℕ) (v) :
    s.size ((first s M t).task v).d := by
  by_cases h : v∈M <;> simp [first,h,Spec.size]

theorem size_last (s : Spec) (M : Finset (Fin n)) (t : ℕ) (v) :
    s.size ((last s M t).task v).d := by
  by_cases h : v∈M <;> simp [last,h,Spec.size]

def pick (s : Spec) (M : Finset (Fin n)) (V F : Row n) (t) : (net s M t).Pick :=
  Sum.elim (Sum.elim (Copy.get (first s M t) (V-F)) (Copy.get (last s M t) V)) (fun _ => true)

theorem Debit.turn (h : Debit s M V F k) (b : banded s C V) (v : Fin n) :
    s.time ((Mix.first s M t).task v).d * (V-F) v +
    s.time ((last s M t).task v).d * V v + s.x*F v = (s.x+s.y)*V v := by
  by_cases r : v∈M
  · simp only [Mix.first,last,r,↓reduceIte,Spec.time_a,Spec.time_b,Pi.sub_apply]
    rw [add_right_comm,← mul_add,Nat.sub_add_cancel (h.le b v),add_mul]
  have e : F v=0 := (h.legal v).resolve_right fun a => r a.1
  simp [Mix.first,last,r,e,add_mul,add_comm]

theorem Debit.value (h : Debit s M V F k) (b : banded s C V) :
    ((net s M t).gain s (pick s M V F t)+k*s.ca)*s.scale = (s.x+s.y)*C := by
  have g := Finset.sum_congr (s₁:=univ) rfl (fun i _ => h.turn t b i)
  simp only [sum_add_distrib,← mul_sum,h.sum,b.1] at g
  have a := (h.first b t).pay (size_first s M t)
  have c := (last_supply b M t).pay (size_last s M t)
  have d : (back s n t).gain s (fun _ => true)=s.ca := by
    change (∑ _i : Unit, s.fee s.a)=_
    simp
  have j := Block.combined (Mix.first s M t).net (last s M t).net s
      (Copy.get _ (V-F)) (Copy.get _ V)
  have l := Block.combined ((Mix.first s M t).net.plus (last s M t).net)
    (back s n t) s (Sum.elim (Copy.get _ (V-F)) (Copy.get _ V)) (fun _ => true)
  change (_+_)*_=_
  refine (congrArg (fun v => (v+k*s.ca)*s.scale) l).trans ?_
  rw [j,d,← g,← a,← c]
  unfold Spec.x Spec.scale
  ring
end Mix

end Twin.Capsule

