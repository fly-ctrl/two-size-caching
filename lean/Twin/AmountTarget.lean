import Twin.AmountResidue

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {H : ℕ}

def large (s : Spec) (H Z : ℕ) := Gap.unitFee s∣Z ∧ 2*(H+s.cb*(2*s.ca))≤Z
def total (s : Spec) (H X Y : ℕ) := H+(s.ca*X+s.cb*Y)
def Tail (s : Spec) (H X Y : ℕ) := s.ca≤Y ∧ H+s.cb*Y≤s.ca*X

theorem tail_size (h : sumFee s H) (g : large s H Z) :
    ∃ X Y,Tail s H X Y ∧ total s H X Y=Z ∧ X+Y≤Z := by
  obtain ⟨l,o⟩ := g
  obtain ⟨v,k,f⟩ := residue (s:=s) (Nat.dvd_sub l (feeMultiple h))
  let y := v+s.ca
  have e : s.cb*y ≡ Z-H [MOD s.ca] := by
    apply Nat.ModEq.trans _ f
    unfold y Nat.ModEq
    rw [mul_add,Nat.add_mul_mod_self_right]
  have u : y≤2*s.ca := by unfold y;omega
  have m := Nat.mul_le_mul_left s.cb u
  obtain ⟨x,w⟩ := (Nat.modEq_iff_dvd' (show s.cb*y≤Z-H by omega)).mp e
  refine ⟨x,y,⟨Nat.le_add_left ..,by omega⟩,by unfold total;omega,?_⟩
  have := Nat.le_mul_of_pos_left x s.hca
  have := Nat.le_mul_of_pos_left y s.hcb
  omega

theorem economical (s : Spec) (H : ℕ) : Tail s H (H+s.cb*s.ca) s.ca :=
  ⟨le_rfl,Nat.le_mul_of_pos_left _ s.hca⟩

def canonical (s : Spec) (H : ℕ) := total s H (H+s.cb*s.ca) s.ca

theorem linearly (s : Spec) (H : ℕ) :
    canonical s H=(s.ca+1)*(H+s.cb*s.ca) := by unfold canonical total;ring

def admissible (s : Spec) (Z z : ℕ) :=
  z≤Z ∧ sumFee s z ∧ allowed s (Z-z)

def rule (s : Spec) (P : Prop) (Z z : ℕ) := admissible s Z z ∧ (z=Z → P)

theorem apex (g : sumFee s Z) (P) : rule s P Z Z ↔ P := by
  have h : admissible s Z Z := by
    rw [admissible,Nat.sub_self]
    exact ⟨le_rfl,g,allowed.empty _⟩
  simp [rule,h]

theorem lower {P} (a : d<Z) : rule s P Z d ↔ admissible s Z d := by
  simp [rule,a.ne]

end
end Twin.Amount

