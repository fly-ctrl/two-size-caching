import Twin.SeamOutcome

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

namespace Outcome
variable {P : Prop} {Z : ℕ} {x : I → ℝ} (h : Outcome P s L C Z x)

def realizes (w : L.Word s) (C B : ℕ) :=
  ∃ z u, (∀ b,w.input.Run b C z ∧ w.input.Places b z C u) ∧ w.input.cost s z=B

theorem realize {k} (g : plan L s C Z k) : realizes h.proper C (L.budget s Z+k) := by
  obtain ⟨p,d,e,v⟩ := g
  have q := e.execute h.proper
  refine ⟨_,_,q,?_⟩
  have a := h.proper.bill (q true).1
  rw [h.proper.hits_retain] at a
  have := h.fees
  unfold Line.budget
  omega

theorem fallback : realizes h.proper C (L.budget s Z+Gap.least s) :=
  h.realize h.default

theorem fixed (a : P) : realizes h.proper C (L.budget s Z) :=
  h.realize (h.success a)

theorem allowed (B) (b : Bool) (a : L.budget s Z≤B ∧ (P ∨ L.budget s Z+Gap.least s≤B)) :
    h.proper.input.Static s b C B := by
  rcases a with ⟨u,g|g⟩
  · obtain ⟨z,d,q,e⟩ := h.fixed g
    exact ⟨z,d,(q b).1,(q b).2,e.trans_le u⟩
  obtain ⟨z,d,q,e⟩ := h.fallback
  exact ⟨z,d,(q b).1,(q b).2,e.trans_le g⟩

theorem cache (b) (B) : h.proper.input.CacheYes s b C B ↔
    L.budget s Z≤B ∧ (P ∨ L.budget s Z+Gap.least s≤B) := by
  constructor
  · rintro ⟨z,q,d⟩
    obtain ⟨a,f⟩ := h.cost b z q
    exact ⟨a.trans d,f.imp_right (fun t => t.trans d)⟩
  exact fun a => Input.weak _ (h.allowed B b a)

theorem static (b) (B) : h.proper.input.Static s b C B ↔
    L.budget s Z≤B ∧ (P ∨ L.budget s Z+Gap.least s≤B) :=
  ⟨fun e => (h.cache b B).mp (Input.weak _ e),h.allowed B b⟩

theorem twice : h.proper.input.Twice s := h.proper.input_twice
end Outcome

namespace Dock
variable {v : ℕ} {F : Formula v} {p q : I → Bool}
variable (h : Dock s L (capacity s v) n p q)
include h
theorem result {P : Prop} (a : begins F) (b : ∃ x,F.sat x) (c : P ↔ signedOff F) :
    Outcome P s (wire L n s F) (capacity s v) (optimum L s p F)
      (Sum.elim (L.units p) (vector s F)) :=
  ⟨(h.joint F).word,(h.fractional a).1,(h.fractional a).2,h.fallback a b,
    fun g => h.yes a (c.mp g),fun r g => (h.cannot a b r g).imp_right c.mpr⟩
end Dock

end
end Twin.Seam

