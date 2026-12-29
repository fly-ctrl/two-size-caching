import Twin.MistSend

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Blend
open Capsule.Mix
variable {n : ℕ} {s : Spec} {M : Finset (Fin n)} {t C : ℕ} {V U F : Row n}

structure Change (s : Spec) (M : Finset (Fin n)) (U V F : Row n) : Prop where
  add : ∀ i,U i+F i=V i
  marked : ∀ i,F i≠0 → i∈M
  sum : (∑ i,F i)=s.a

theorem cover (h : Freight s M t U V) (d : Change s M U V F)
    (tot : (∑ i,V i)=C) :
    Saturated (net s M t) (plan s M t U V) C t (finish s t) := by
  constructor
  · intro u l r
    rw [h.volume,← tot,← d.sum]
    congr 1
    have e : (if t≤u ∧ u<t+s.x then ∑ i,F i else 0)=
        ∑ i, if t≤u ∧ u<t+s.x then F i else 0 := by
      by_cases a : t≤u ∧ u<t+s.x <;> simp [a]
    rw [e,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := d.add i
    by_cases q : F i=0
    · split_ifs <;> omega
    have a : mid s M t i=t+s.x := if_pos (d.marked i q)
    split_ifs <;> omega
  intro u l r i
  rw [h.starts l,h.stops r,Nat.cast_le,← d.sum]
  have e : (if t+s.x=u then ∑ j,F j else 0)=
      ∑ j, if t+s.x=u then F j else 0 := by
    by_cases a : t+s.x=u <;> simp [a]
  rw [e,part,part,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have := d.add j
  by_cases q : F j=0
  · split_ifs <;> omega
  have a : mid s M t j=t+s.x := if_pos (d.marked j q)
  split_ifs <;> omega

theorem starts_bound (h : Freight s M t U V) (d : Change s M U V F) (r) :
    incoming (net s M t) (plan s M t U V) t r≤pre V r := by
  rw [plan,entry,h.ship.read]
  by_cases m : n<r
  · rw [if_pos m,← Nat.cast_add,Nat.cast_le,pre_end _ m.le,pre_end _ m.le,pre_all,pre_all,
      ← d.sum,← sum_add_distrib]
    exact (sum_congr rfl fun i _ => d.add i).le
  rw [if_neg m,add_zero,Nat.cast_le,pre,pre]
  apply sum_le_sum
  intro i _
  have := d.add i
  split <;> omega
end Blend

end
end Twin.Mist

