import Twin.TallyCount

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

def slope (s : Spec) := Gap.least s/Gap.unitFee s
def base (s : Spec) (V : ℕ) := 2*(V+s.cb*(2*s.ca)+1)
def mark (s : Spec) (V n : ℕ) :=
  Gap.unitFee s*((base s V+n)*slope s+missing s-1)
def rank (s : Spec) (V q : ℕ) := (base s V+q)*slope s

theorem factor (s) : Gap.unitFee s*slope s=Gap.least s :=
  Nat.mul_div_cancel' (Gap.multiple (Gap.minimum s).2)

theorem positive (s) : 0<slope s := by
  have := (Gap.minimum s).1
  by_contra! g
  have a := factor s
  rw [Nat.eq_zero_of_le_zero g,mul_zero] at a
  omega

theorem offset (s : Spec) (V n) : base s V≤(base s V+n)*slope s :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (positive s))

theorem highMark (s : Spec) (V n) : large s V (mark s V n) := by
  have := offset s V n
  have k : 0<Gap.unitFee s := Nat.gcd_pos_of_pos_left _ s.hca
  refine ⟨dvd_mul_right ..,le_trans ?_ (Nat.le_mul_of_pos_left _ k)⟩
  unfold base at *
  omega

theorem decode {V} (e : W+Gap.least s*r=mark s V n) (g : q+r=n) :
    rank s V q+missing s=W/Gap.unitFee s+1 := by
  have k : 0<Gap.unitFee s := Nat.gcd_pos_of_pos_left _ s.hca
  have u : W=Gap.unitFee s*(rank s V q+missing s-1) := by
    apply Nat.add_right_cancel (m:=Gap.least s*r)
    rw [e,mark,← factor s,mul_assoc,← mul_add]
    congr 1
    rw [← g,← add_assoc,add_mul (base s V+q),mul_comm (slope s) r]
    have := offset s V q
    have : 2≤base s V := by unfold base;omega
    unfold rank
    omega
  have := offset s V q
  have : 2≤base s V := by unfold base;omega
  rw [u,Nat.mul_div_cancel_left _ k]
  unfold rank
  omega

theorem recover (s : Spec) (V q) : rank s V q/slope s-base s V=q := by
  rw [rank,Nat.mul_div_cancel _ (positive s),Nat.add_sub_cancel_left]

end
end Twin.Tally
