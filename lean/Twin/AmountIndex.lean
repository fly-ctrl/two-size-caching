import Twin.AmountTuning

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {H : ℕ}

def largeCount (s : Spec) (H Z : ℕ) :=
  let r := (Z-H)/Gap.unitFee s
  ((Nat.gcdB s.ca s.cb*r)%s.ca).toNat+s.ca

def smallCount (s : Spec) (H Z : ℕ) :=
  (Z-H-s.cb*largeCount s H Z)/s.ca

theorem choice (a : sumFee s H) (b : large s H Z) :
    let X := smallCount s H Z
    let Y := largeCount s H Z
    Tail s H X Y ∧ total s H X Y=Z ∧ X+Y≤Z := by
  obtain ⟨u,h⟩ := b
  let r := (Z-H)/Gap.unitFee s
  let w := Nat.gcdB s.ca s.cb*r
  let y := largeCount s H Z
  let x := smallCount s H Z
  have e : (↑(Z-H:ℕ):ℤ) =
      s.ca*(Nat.gcdA s.ca s.cb*r)+s.cb*w := by
    have l : Gap.unitFee s*r=Z-H := Nat.mul_div_cancel' (Nat.dvd_sub u (feeMultiple a))
    have f := congrArg (Nat.cast : ℕ → ℤ) l
    rw [Nat.cast_mul,Gap.unitFee,Nat.gcd_eq_gcd_ab] at f
    rw [← f]
    unfold w
    ring
  have g : 0<(s.ca:ℤ) := Nat.cast_pos.mpr s.hca
  have p := Int.emod_nonneg w g.ne'
  have t := Int.emod_lt_of_pos w g
  have c : y=(w%s.ca).toNat+s.ca := rfl
  have o : s.cb*y ≡ Z-H [MOD s.ca] := by
    rw [Nat.modEq_iff_dvd,c,Nat.cast_mul,Nat.cast_add,Int.toNat_of_nonneg p,e]
    refine ⟨Nat.gcdA s.ca s.cb*r+s.cb*(w/s.ca)-s.cb,?_⟩
    have := congrArg (fun m => (s.cb:ℤ)*m) (Int.emod_add_mul_ediv w s.ca)
    linarith
  have m := Nat.mul_le_mul_left s.cb (show y≤2*s.ca by omega)
  have f : s.ca*x=Z-H-s.cb*y :=
    Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (by omega : s.cb*y≤Z-H)).mp o)
  change Tail s H x y ∧ total s H x y=Z ∧ x+y≤Z
  have := Nat.le_mul_of_pos_left x s.hca
  have := Nat.le_mul_of_pos_left y s.hcb
  exact ⟨⟨by omega,by omega⟩,by unfold total;omega,by omega⟩

end
end Twin.Amount

