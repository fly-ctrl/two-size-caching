import Twin.AmountImage

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {H z : ℕ} {B : ℕ}

structure Exact (P : Prop) (s : Spec) (L : Line I) (C Z : ℕ) (x : I → ℝ) : Prop where
  optimal : Cert L s C Z x
  integral : ∀ i,∃ m : ℕ,x i=m
  fee : sumFee s Z
  yes : ∀ z,rule s P Z z → holds L s C z
  no : ∀ p,L.Fits p C → rule s P Z (L.value s p)

theorem complete (a : SourcePlan P s L C H x) (b : Tail s H X Y)
    (m : ∀ i,∃ k : ℕ,x i=k) :
    Exact P s (extend L s X Y) C (total s H X Y)
      (Sum.elim x (Sum.elim (fullAmounts s.a X) (fullAmounts s.b Y))) := by
  refine ⟨a.cert X Y,?_,a.allFees X Y,fun _ => a.place b,fun _ => necessary a⟩
  rintro (i|j|k)
  · exact m i
  · exact ⟨s.a,if_pos (decide_eq_true j.isLt)⟩
  exact ⟨s.b,if_pos (decide_eq_true k.isLt)⟩

def chargeRule (L : Line I) (s : Spec) (P : Prop) (Z B : ℕ) :=
  ∃ z,B+z=2*L.allFees s ∧ rule s P Z z

namespace Exact
variable (e : Exact P s L C Z x)
include e

theorem bill (g : rule s P Z z) : z≤2*L.allFees s ∧
    Outcome.realizes e.optimal.word C (L.budget s z) := by
  have h := occupied e.optimal.word (e.yes _ g)
  obtain ⟨p,d,b,v,q⟩ := h.1
  have l := e.optimal.word.bill
    (e.optimal.word.inject ((e.optimal.word.optional_iff p).mpr b))
  rw [e.optimal.word.hits_retain,q] at l
  exact ⟨by omega,h.2⟩

theorem amounts (z) : (found L s C z ↔ rule s P Z z) ∧
    (stable L s C z ↔ rule s P Z z) ∧ (holds L s C z ↔ rule s P Z z) := by
  have h : found L s C z → rule s P Z z := by
    rintro ⟨p,g,rfl⟩
    exact e.no p g
  have g : stable L s C z → found L s C z := by
    rintro ⟨p,_,m,_,l⟩
    exact ⟨p,m,l⟩
  have u (b : holds L s C z) := (occupied e.optimal.word b).1
  exact ⟨⟨h,g ∘ u ∘ e.yes z⟩,⟨h ∘ g,u ∘ e.yes z⟩,⟨h ∘ g ∘ u,e.yes z⟩⟩

theorem payments (b B) :
    (hitBill e.optimal.word.input s b C B ↔ chargeRule L s P Z B) ∧
    (stayBill e.optimal.word.input s b C B ↔ chargeRule L s P Z B) ∧
    (Outcome.realizes e.optimal.word C B ↔ chargeRule L s P Z B) := by
  have h (m : hitBill e.optimal.word.input s b C B) : chargeRule L s P Z B := by
    obtain ⟨z,t,d⟩ := costing e.optimal.word m
    exact ⟨z,d,(e.amounts z).1.mp t⟩
  have g (m : stayBill e.optimal.word.input s b C B) :
      hitBill e.optimal.word.input s b C B := by
    obtain ⟨y,_,u,_,k⟩ := m
    exact ⟨_,u,k⟩
  have u (m : Outcome.realizes e.optimal.word C B) :
      stayBill e.optimal.word.input s b C B := by
    obtain ⟨y,d,w,k⟩ := m
    exact ⟨y,d,(w b).1,(w b).2,k⟩
  have l (m : chargeRule L s P Z B) : Outcome.realizes e.optimal.word C B := by
    obtain ⟨z,o,r⟩ := m
    have i := (e.bill r).2
    rwa [show L.budget s z=B by unfold Line.budget;omega] at i
  exact ⟨⟨h,g ∘ u ∘ l⟩,⟨h ∘ g,u ∘ l⟩,⟨h ∘ g ∘ u,l⟩⟩

end Exact

end
end Twin.Amount

