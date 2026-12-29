import Twin.SeamPad

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {s : Spec} {C Z M : ℕ} {P : Prop} {I : Type} [Fintype I] {L : Line I} {x : I → ℝ}

theorem Outcome.bounded (a : Outcome P s L C Z x) (e : Fintype.card I ≤ M) :
    a.proper.input.len≤2*M ∧ Z≤M*max s.ca s.cb ∧
    L.budget s Z+Gap.least s ≤ 2*M*max s.ca s.cb := by
  have b : L.allFees s≤M*max s.ca s.cb := by
    apply le_trans _ (Nat.mul_le_mul_right _ e)
    rw [← card_univ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    unfold Spec.fee
    split
    exacts [le_max_left ..,le_max_right ..]
  have h : Gap.least s≤Z := by
    obtain ⟨p,_,_,eq⟩ := a.default
    omega
  refine ⟨?_,a.fees.trans b,?_⟩
  · change Fintype.card I * 2 ≤ _
    omega
  unfold Line.budget
  rw [Nat.mul_assoc]
  have := a.fees
  omega

theorem Outcome.reduction (a : Outcome P s L C Z x) :
    (L.PathYes s C Z ↔ P) ∧
    ∀ b,(a.proper.input.CacheYes s b C (L.budget s Z) ↔ P) ∧
        (a.proper.input.Static s b C (L.budget s Z) ↔ P) := by
  have d (t : ℕ) : ¬t+Gap.least s≤t := by have := (Gap.minimum s).1;omega
  refine ⟨?_,?_⟩
  · rw [a.path]
    simp only [le_refl,d,or_false,true_and]
  intro b
  rw [a.static,a.cache]
  simp only [le_refl,d,or_false,true_and,and_self]

def Issued (P : Prop) (s : Spec) (C M : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (L : Line I) (Z : ℕ) (y : I → ℕ),
    Fintype.card I ≤ M ∧ Outcome P s L C Z (fun i => (y i:ℝ))

theorem issue {v : ℕ} {F : Formula v} (h : Built s (capacity s v) M)
    (g : begins F) (b : ∃ x,F.sat x) (u : P ↔ signedOff F) :
    Issued P s (capacity s v) (M+(jobs s F+s.h)) := by
  obtain ⟨D,T,p,q,a,e⟩ := h
  let f := D.splitLine 3
  let y : D.Id → ℕ := fun i => if p i then f.size i else 0
  have eq : f.units p=fun i => (y i:ℝ) := by
    funext i
    simp [Line.units,y]
  have r := a.result g b u
  change Outcome _ _ _ _ _ (Sum.elim (f.units p) _) at r
  rw [eq] at r
  refine ⟨D.Id ⊕ (unitNet s F).Id,inferInstance,wire f (row D T) s F,optimum f s p F,
    Sum.elim y (startAmounts s F 0),?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add e (count s F g 0).le
  have z : (fun i => ((Sum.elim y (startAmounts s F 0) i:ℕ):ℝ)) =
      Sum.elim (fun i => (y i:ℝ)) (vector s F) := by
    funext i
    cases i <;> rfl
  rw [z]
  exact r

end
end Twin.Seam
