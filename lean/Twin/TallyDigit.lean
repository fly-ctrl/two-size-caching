import Twin.TallyScale

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

def digit (s : Spec) (i : ℕ) := ∃ u,slope s=2^i*(2*u+1)

theorem index (s) : ∃ i,digit s i := by
  suffices h : ∀ n : ℕ, 0<n → ∃ i u : ℕ,n=2^i*(2*u+1) from h _ (positive s)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one n with k|k
    · obtain ⟨i,u,e⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨i+1,u,by rw [pow_succ,mul_comm (2^i),mul_assoc,← e];omega⟩
    exact ⟨0,n/2,by rw [pow_zero,one_mul];omega⟩

theorem bit (f : digit s i) (V q : ℕ) :
    (rank s V q).testBit i=decide (q%2=1) := by
  obtain ⟨u,e⟩ := f
  have b : 0<2^i := by positivity
  rw [Nat.testBit_eq_decide_div_mod_eq,rank,e,mul_comm (base s V+q),mul_assoc,
    Nat.mul_div_cancel_left _ b,Nat.mul_mod,show (2*u+1)%2=1 by omega,one_mul,
    Nat.mod_mod]
  unfold base
  congr 2
  omega

theorem uniform (h : s.ca=s.cb) : digit s 0 := by
  have l := (Gap.bound s).trans (min_le_left ..)
  have g : Gap.unitFee s=s.ca := by rw [Gap.unitFee,← h,Nat.gcd_self]
  refine ⟨0,?_⟩
  have : slope s≤1 := by
    apply Nat.le_of_mul_le_mul_left _ s.hca
    rw [← g,factor,mul_one,g]
    exact l
  have := positive s
  simp
  omega

theorem proportional (h : s.ca=s.a) (j : s.cb=s.b) : digit s 0 := by
  have g : Gap.unitFee s=Gap.gapUnit s := by rw [Gap.unitFee,h,j,Gap.gapUnit]
  have l := Nat.gcd_pos_of_pos_left s.b s.ha
  exact ⟨0,by rw [slope,Gap.bit s h j,g,Gap.gapUnit,Nat.div_self l];rfl⟩

end
end Twin.Tally

