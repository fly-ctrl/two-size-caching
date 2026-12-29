import Twin.RelaySortedFiles

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable (F : File) (w : ℕ → ℕ) (b : Bool) (s : Spec)

scoped instance : Decidable (history F b w) := by
  unfold history
  infer_instance

scoped instance : Decidable (packing F b w) := by
  unfold packing Apart
  infer_instance

scoped instance : Decidable (inspect F s b w) := by
  unfold inspect
  infer_instance

scoped instance : Decidable (F.full s) := by
  unfold File.full
  infer_instance

scoped instance : Decidable F.indexed := by
  unfold File.indexed
  infer_instance

scoped instance : Decidable F.twice := by
  unfold File.twice
  infer_instance

scoped instance (d : ℕ) : Decidable (s.size d) := by
  unfold Spec.size
  infer_instance

def examine (F : File) (s : Spec) (b : Bool) (w : ℕ → ℕ) :=
  decide (F.full s ∧ (F.indexed ∧ (∀ i : Fin F.n,s.size (F.size i.val)) ∧ F.twice) ∧
    inspect F s b w)

theorem examine_iff :
    storage s b F.code ↔ ∃ w,(∀ i,w i≤F.C+1) ∧ examine F s b w=true := by
  simp only [storage,language_code,placed,examine,decide_eq_true_eq,← twice_iff]
  constructor
  · rintro ⟨v,y,h,a⟩
    obtain ⟨z,p,q⟩ := (verify h).mp a
    exact ⟨z,p,v,y,q⟩
  rintro ⟨g,l,v,⟨h,a⟩,u⟩
  exact ⟨v,⟨h,a⟩,h,(verify h).mpr ⟨g,l,u⟩⟩

end
end Twin.Relay
