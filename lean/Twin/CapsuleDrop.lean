import Twin.CapsuleWash

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {n C r d v u t : ℕ} {V U : Row n} {z : Bool}

theorem steep (a : s.b∣v) (b : s.b∣u) (g : ∃ w,s.a∣w ∧ u≤w ∧ w≤v)
    (l : s.L∣t) (e : t<u) (k : v<t+s.L) : u+s.b ≤ v := by
  obtain ⟨w,i,j,r⟩ := g
  by_cases h : u=v
  · have d : s.L∣u := Nat.lcm_dvd (show s.a∣u by rw [show u=w by omega];exact i) b
    have m : s.L∣u-t := Nat.dvd_sub d l
    have := Nat.le_of_dvd (show 0<u-t by omega) m
    omega
  have y := Nat.le_of_dvd (show 0<v-u by omega) (Nat.dvd_sub a b)
  omega

theorem persist (a : full s C V) (g : (wash s n z d).Run C V U)
    (q : paths n z r) (l : s.L∣t) (e : t<pre U r) (k : pre V r<t+s.L) :
    pre U r+(d+1)*s.b≤pre V r := by
  induction d generalizing U with
  | zero =>
    have f := flush_read g
    rw [zero_add,one_mul]
    exact steep (pre_dvd a.dvd r) (pre_dvd f.1.dvd r) (f.2 r q) l e k
  | succ d ih =>
    rw [wash] at g
    obtain ⟨W,b,h⟩ := g.split
    have m := wash_read b
    obtain ⟨u,j⟩ := flush_read h
    have v := m.2 r q
    have z' := j r (.inl rfl)
    have y : t<pre W r := by
      obtain ⟨_,_,_,_⟩ := z'
      omega
    have := steep (pre_dvd m.1.dvd r) (pre_dvd u.dvd r) z' l e (v.trans_lt k)
    have := ih b y
    rw [Nat.add_mul (d+1),one_mul]
    omega

def rinse (s : Spec) (n : ℕ) (z : Bool) := wash s n z (s.h-1)

theorem filter_drop (a : full s C V) (g : (rinse s n z).Run C V U)
    (q : paths n z r) (l : s.L∣t) (k : pre V r<t+s.L) : pre U r≤t := by
  by_contra! e
  have m := persist a g q l e k
  rw [Nat.sub_add_cancel s.h_pos,mul_comm s.h,s.b_mul_h] at m
  omega

theorem filter_up (a : full s C V) (g : (rinse s n z).Run C V U)
    (q : paths n z r) (l : s.L∣t) (e : t<pre U r) : t+s.L≤pre V r := by
  by_contra! k
  exact e.not_ge (filter_drop a g q l k)

end Twin.Capsule
