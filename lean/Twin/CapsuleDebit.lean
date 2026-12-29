import Twin.CapsuleConflict

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {n : ℕ} {s : Spec} {M : Finset (Fin n)} {V F : Row n} {k C : ℕ}

structure Debit (s : Spec) (M : Finset (Fin n)) (V F : Row n) (k : ℕ) : Prop where
  legal : ∀ v,F v=0 ∨ (v∈M ∧ F v=s.a)
  required : ∀ v,v∈M → V v=2*s.L → F v=s.a
  sum : (∑ v,F v)=(k+1)*s.a
  used : ∃ v,F v=s.a

theorem room (s : Spec) : 2*s.a≤s.L := by
  have p : 2≤s.m := by
    have a := s.m_pos
    have := s.hab
    have := s.b_le
    by_contra h
    have e := s.a_mul_m
    rw [show s.m=1 by omega,mul_one] at e
    omega
  exact (Nat.mul_le_mul_right s.a p).trans_eq ((Nat.mul_comm _ _).trans s.a_mul_m)

theorem Debit.le (h : Debit s M V F k) (b : banded s C V) (v : Fin n) :
    F v≤V v := by
  have := b.2 v
  have := h.legal v
  have := s.a_le
  omega

theorem Debit.first (h : Debit s M V F k) (b : banded s C V) (t : ℕ) :
    Copy.Supply (Mix.first s M t) (V-F) := by
  have lo := room s
  have hg : s.a * (2*s.m-1)+s.a=2*s.L := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := s.m_pos;omega),
        mul_left_comm,s.a_mul_m]
  have hw : s.b * (2*s.h)=2*s.L := by rw [mul_left_comm,s.b_mul_h]
  have K (v) : s.a ∣ V v ∧ s.b∣V v := by
    have y : s.L∣V v := by rcases b.2 v with a|a <;> simp [a]
    exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) y,dvd_trans (Nat.dvd_lcm_right _ _) y⟩
  constructor
  · intro v
    by_cases hv : v∈M <;> simp [Mix.first,hv,s.ha,s.hb]
  · intro v
    have a := h.legal v
    by_cases g : v∈M
    · simp only [Mix.first,g,↓reduceIte,Pi.sub_apply]
      apply Nat.dvd_sub (K _).1
      rcases a with x|x
      · simp [x]
      rw [x.2]
    simp [Mix.first,g,show F v=0 by tauto,(K v).2]
  · intro v
    have a := h.legal v
    have := b.2 v
    simp only [Mix.first,Pi.sub_apply]
    split
    next r =>
      rcases b.2 v with y|y
      · omega
      rw [h.required v r y]
      omega
    omega
  · intro v
    have a := h.legal v
    have := b.2 v
    have := s.b_le
    simp only [Mix.first,Pi.sub_apply]
    split
    · omega
    next r =>
      rw [show F v=0 by tauto]
      omega

theorem last_supply (b : banded s C V) (M : Finset (Fin n)) (t) :
    Copy.Supply (last s M t) V := by
  have l := s.a_le
  have r := s.b_le
  have d (v) : s.L∣V v := by rcases b.2 v with a|a <;> simp [a]
  constructor
  · intro v
    by_cases hv : v∈M <;> simp [last,hv,s.ha,s.hb]
  · intro v
    simp only [last]
    split
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (d v)
    exact dvd_trans (Nat.dvd_lcm_left _ _) (d v)
  · intro v
    have := b.2 v
    simp only [last]
    split <;> rw [mul_left_comm] <;> simp <;> omega
  intro v
  have := b.2 v
  simp only [last]
  split <;> omega
end Mix

end Twin.Capsule
