import Twin.RaysAnswer

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Line
variable {s : Spec} {C Z M : ℕ} {P : Prop} {I : Type} [Fintype I] {L : Line I} {x : I → ℝ}

theorem Result.bounded (a : Result P s L C Z x) (e : Fintype.card I ≤ M) :
    a.proper.input.len≤2*M ∧ Z≤M*max s.ca s.cb ∧
    L.budget s Z+gap s ≤ 2*M*max s.ca s.cb := by
  have b : L.allFees s≤M*max s.ca s.cb := by
    apply le_trans _ (Nat.mul_le_mul_right _ e)
    rw [← card_univ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    unfold Spec.fee
    split
    exacts [le_max_left ..,le_max_right ..]
  have h : gap s≤Z := by
    obtain ⟨p,_,_,eq⟩ := a.default
    omega
  refine ⟨?_,a.fees.trans b,?_⟩
  · change Fintype.card I * 2 ≤ _
    omega
  unfold Line.budget
  rw [Nat.mul_assoc]
  have := a.fees
  omega

theorem Result.reduction (a : Result P s L C Z x) :
    (L.PathYes s C Z ↔ P) ∧
    ∀ b,(a.proper.input.CacheYes s b C (L.budget s Z) ↔ P) ∧
        (a.proper.input.Static s b C (L.budget s Z) ↔ P) := by
  have d (t : ℕ) : ¬t+gap s≤t := by have := s.hca;have := s.hcb;unfold gap change;split <;> omega
  refine ⟨?_,?_⟩
  · rw [a.path]
    simp only [le_refl,d,or_false,true_and]
  intro b
  rw [a.static,a.cache]
  simp only [le_refl,d,or_false,true_and,and_self]

end

end Twin.Rays
