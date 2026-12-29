import Twin.RaysLocal

namespace Twin.Rays
open Finset Capsule Row

namespace Turn
variable {n t C D : ℕ} {s : Spec} {M : Finset (Fin n)}
open Capsule.Mix

variable {p : (net s M t).Pick}

def drop (s : Spec) (M : Finset (Fin n)) (t : ℕ) (p : (net s M t).Pick) (C : ℕ) :=
  (C-head s M t p)+(C-tail s M t p)+
    if s.x=s.y then 0 else C-center s M t p

theorem bands (co : Nat.Coprime s.a s.b) (d : s.L∣C)
    (q : Charge s (net s M t) p C t (Mix.finish s t) D) (small : D<limit s) :
    (D=0 ∨ bottom s≤D) ∧ s.a + drop s M t p C < s.L := by
  let E := (C-head s M t p)+(C-tail s M t p)
  have a := s.hx
  have b := s.hy
  have u := s.hab
  have h : head s M t p≤C := q.hold t le_rfl (by unfold Mix.finish;omega)
  have j : tail s M t p≤C := q.hold _ (by unfold Mix.finish;omega)
    (by unfold Mix.finish;omega)
  have i : center s M t p≤C := q.hold _ (by omega) (by unfold Mix.finish;omega)
  have w := balance s M t p
  have l : count s M t p s.a + count s M t p s.b + E = C+C := by
    unfold E
    omega
  have ac : s.a∣C := dvd_trans (Nat.dvd_lcm_left _ _) d
  have bc : s.b∣C := dvd_trans (Nat.dvd_lcm_right _ _) d
  have x := aligned s M t p s.a
  have y := aligned s M t p s.b
  have k := q.price
  rw [fee,show Mix.finish s t-t=s.x+s.y by unfold Mix.finish;omega] at k
  have v := small.trans_le (bound_small s)
  have z := small.trans_le (bound_large s)
  have eq : s.L=s.a*s.b := by
    have d := Nat.gcd_mul_lcm s.a s.b
    rw [show s.a.gcd s.b=1 from co,one_mul] at d
    exact d
  unfold drop bottom
  change _ ∧ s.a + (E+_) < _
  rcases lt_trichotomy s.x s.y with f|f|f
  · have e := core s M t p f.ne
    rw [if_pos f] at e
    have m : D < (s.y-s.x)*(s.b*s.a) := by
      simp only [limit,if_neg f.ne,max_eq_right f.le,min_eq_left f.le] at small
      rw [mul_comm s.b,← eq,mul_comm (s.y-s.x)]
      omega
    rw [add_comm (s.x*_)] at k
    rw [add_comm s.x s.y] at k
    rw [add_comm (count s M t p s.a)] at l
    have r := local_bound f s.hb co.symm bc ac y x l (e ▸ i) k m v z u.ne'
    rw [max_eq_right f.le,if_neg f.ne, e,eq, mul_comm s.a s.b]
    rw [min_eq_right u.le,add_assoc] at r
    exact r
  · have t' : D=s.x*E := by
      rw [← f] at k
      have r := congrArg (s.x * ·) l
      nlinarith only [k,r]
    rw [max_eq_left f.ge,if_pos f,add_zero,eq]
    have o := s.ha
    have y' : E<s.a := by
      rw [mul_comm s.a,t'] at v
      exact Nat.lt_of_mul_lt_mul_left v
    have m : 2*s.a≤s.a*s.b := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    by_cases e : E=0
    · rw [e,mul_zero] at t'
      omega
    have := Nat.le_mul_of_pos_right s.x (by omega : 0<E)
    omega
  have e := core s M t p f.ne'
  rw [if_neg f.not_gt] at e
  have m : D < (s.x-s.y)*(s.a*s.b) := by
    simp only [limit,if_neg f.ne',max_eq_left f.le,min_eq_right f.le] at small
    rw [← eq,mul_comm (s.x-s.y)]
    omega
  have r := local_bound f s.ha co ac bc x y l (e ▸ i) k m z v u.ne
  rw [max_eq_left f.le,if_neg f.ne', e,eq]
  rw [min_eq_left u.le,add_assoc] at r
  exact r

end Turn

end Twin.Rays
