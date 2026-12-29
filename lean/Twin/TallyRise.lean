import Twin.AmountComplete

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

def step (s : Spec) (i : ℕ) := allowed s (Gap.least s+i)

inductive Grow (condition : ℕ → Prop) : ℕ → Prop
 | zero : Grow condition 0
 | more {i j : ℕ} : 0<i → condition i → Grow condition j → Grow condition (i+j)

def Blow (s : Spec) := Grow (step s)

namespace Blow

theorem zero : Blow s 0 := Grow.zero
theorem more (p : 0<i) (q : step s i) (g : Blow s j) : Blow s (i+j) :=
  Grow.more p q g

theorem add (a : Blow s i) (b : Blow s j) : Blow s (i+j) := by
  induction a with
  | zero => simpa only [zero_add] using b
  | more h k _ ih => rw [add_assoc]; exact more h k ih

theorem next (a : step s i) : Blow s i := by
  rcases Nat.eq_zero_or_pos i with h|h
  · rw [h];exact zero
  simpa only [add_zero] using more h a (zero (s:=s))

theorem prior (a : allowed s d) : Blow s d :=
  next (allowed.add (Gap.minimum s).2 a)

theorem lattice (a : Blow s d) : Gap.unitFee s ∣ d := by
  induction a with
  | zero => exact dvd_zero _
  | @more i j _ g _ ih =>
    have := Gap.multiple (show allowed s (Gap.least s+i) from g)
    exact dvd_add ((Nat.dvd_add_iff_right (Gap.multiple (Gap.minimum s).2)).mpr this) ih

theorem conductor (a : Gap.unitFee s ∣ d) (b : s.ca*s.cb≤d) : Blow s d :=
  prior (allowed.of_fee (fullFee a b))

theorem pop (a : Blow s d) (b : d≤r+1) :
    ∃ i j,i+j=d ∧ j≤r ∧ step s i ∧ Blow s j := by
  cases a with
  | zero => exact ⟨0,0,rfl,by omega,by simpa only [step,add_zero,allowed] using
      (Gap.minimum s).2,zero⟩
  | more h g u => exact ⟨_,_,rfl,by omega,g,u⟩

end Blow

end
end Twin.Tally
