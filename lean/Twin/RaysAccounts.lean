import Twin.RaysFlush

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Capsule.Mix Turn
variable {M : Finset (Fin n)} {t : ℕ} {p : (net s M t).Pick}

theorem report (ne : s.x≠s.y) (g : s.L∣C)
    (q : Charge s (net s M t) p C t (Mix.finish s t) D) :
    let E := C-head s M t p+(C-Turn.tail s M t p)
    let m := C-center s M t p
    D=cost s E m ∧ (E=0 → s.L∣m) := by
  let E := C-head s M t p+(C-Turn.tail s M t p)
  have a := s.hx
  have b := s.hy
  have h : head s M t p≤C := q.hold t le_rfl (by unfold Mix.finish;omega)
  have j : Turn.tail s M t p≤C := q.hold _ (by unfold Mix.finish;omega)
    (by unfold Mix.finish;omega)
  have i : center s M t p≤C := q.hold _ (by omega) (by unfold Mix.finish;omega)
  have w := balance s M t p
  have l : count s M t p s.a + count s M t p s.b + E = C+C := by
    unfold E
    omega
  have ac : s.a∣C := dvd_trans (Nat.dvd_lcm_left _ _) g
  have bc : s.b∣C := dvd_trans (Nat.dvd_lcm_right _ _) g
  have x := Turn.aligned s M t p s.a
  have y := Turn.aligned s M t p s.b
  have k := q.price
  rw [Turn.fee,show Mix.finish s t-t=s.x+s.y by unfold Mix.finish;omega] at k
  have o := core s M t p ne
  change D=cost s E _ ∧ (E=0 → _)
  unfold cost base change
  rcases lt_or_gt_of_ne ne with r|r
  · rw [if_pos r] at o
    rw [add_comm (s.x*_)] at k
    rw [add_comm s.x s.y] at k
    rw [add_comm (count s M t p s.a)] at l
    rw [o,max_eq_right r.le,min_eq_left r.le,add_comm (s.x*E)]
    have m : count s M t p s.b≤C := o ▸ i
    refine ⟨price_eq r l m k,fun e => Nat.lcm_dvd ?_ (Nat.dvd_sub bc y)⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [diff ac x l m,e,Nat.zero_mod]
  rw [if_neg r.not_gt] at o
  rw [o,max_eq_left r.le,min_eq_right r.le,add_comm (s.y*E)]
  have m : count s M t p s.a≤C := o ▸ i
  refine ⟨price_eq r l m k,fun e => Nat.lcm_dvd (Nat.dvd_sub ac x) ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [diff bc y l m,e,Nat.zero_mod]

end Border

end

end Twin.Rays
