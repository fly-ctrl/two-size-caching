import Twin.PaceFull
import Twin.PaceFinite

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

def binary (n : ℕ) := 0<n ∧ ∀ j : Fin n, n % (2*j.val+3)≠0
instance (n : ℕ) : Decidable (binary n) := by unfold binary;infer_instance

theorem odd_not (j d : ℕ) : ¬ (2*j+3) ∣ 2^d := by
  induction d with
  | zero =>
    rw [pow_zero]
    intro e
    have := Nat.le_of_dvd (by decide : 0<(1:ℕ)) e
    omega
  | succ d ih =>
    rintro ⟨k,h⟩
    rw [pow_succ'] at h
    have u : k%2=0 := by
      have c := congrArg (fun n => n%2) h
      rw [Nat.mul_mod_right,Nat.mul_mod,Nat.add_mod,Nat.mul_mod_right] at c
      simpa using c.symm
    have e := Nat.div_add_mod k 2
    rw [u,add_zero] at e
    apply ih
    refine ⟨k/2,?_⟩
    have m : 2*2^d=2*((2*j+3)*(k/2)) := by
      rw [h,←Nat.mul_assoc 2,Nat.mul_comm 2 (2*j+3),Nat.mul_assoc,e]
    omega

theorem binary_iff (n : ℕ) : binary n ↔ ∃ d : ℕ, n=2^d := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
    rintro ⟨h,p⟩
    by_cases y : n=1
    · exact ⟨0,y⟩
    have r : n%2=0 := by
      by_contra v
      have a := p ⟨n/2-1,by omega⟩
      change n%(2*(n/2-1)+3) ≠ 0 at a
      rw [show 2*(n/2-1)+3=n by omega,Nat.mod_self] at a
      exact a rfl
    obtain ⟨d,b⟩ := ih (n/2) (by omega) (by
      refine ⟨by omega,?_⟩
      intro j q
      have a : (2*j.val+3)∣n/2 := Nat.dvd_of_mod_eq_zero q
      have g : (2*j.val+3)∣n := Nat.dvd_trans a ⟨2,by omega⟩
      exact p ⟨j.val,by omega⟩ (Nat.mod_eq_zero_of_dvd g))
    exact ⟨d+1,by rw [pow_succ];omega⟩
  rintro ⟨d,rfl⟩
  exact ⟨Nat.two_pow_pos _,fun j a => odd_not _ _ (Nat.dvd_of_mod_eq_zero a)⟩

def upperBit (n : ℕ) := 2^(n.log2+1)
theorem bit_bound {n : ℕ} (h : 0<n) : upperBit n≤2*n := by
  rw [upperBit,pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le h.ne')

theorem ceiling {n i : ℕ} (h : 0<n) (b : i≤2*n) :
    (n<i ∧ binary i) ↔ i=upperBit n := by
  rw [binary_iff]
  constructor
  · rintro ⟨g,d,rfl⟩
    have l := (Nat.log2_lt h.ne').mpr g
    have u : d<n.log2+1+1 := by
      apply (Nat.pow_lt_pow_iff_right (a:=2) (by decide)).mp
      rw [pow_succ']
      exact b.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide))
    rw [show d=n.log2+1 by omega]
    rfl
  rintro rfl
  exact ⟨Nat.lt_log2_self,_,rfl⟩

end RAM

end
end Twin.Pace
