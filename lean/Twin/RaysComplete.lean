import Twin.RaysWindow

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

open Capsule.CNF Make
variable (G : Source v) (A : Start.Setup s (2*CNF.mass G))

/-- Any two simultaneous lower bounds, with either service rule, on the actual word. -/
theorem all (co : Nat.Coprime s.a s.b) (d : pays s r) (e k) (b : Bool) :
    let L := Make.path G A
    let C := cap G s
    let w := (result G A co).proper
    let f := range L s r (U G s) (V G s) e k
    let q := frontier s r e k ∨ ∃ x,sat G x
    ((∃ p,L.Fits p C ∧ f p) ↔ q) ∧ ((∃ p z,Physical L p C z ∧ f p) ↔ q) ∧
    ((∃ z,w.input.Run b C z ∧ f (L.hits z)) ↔ q) ∧
    ((∃ z a,w.input.Run b C z ∧ w.input.Places b z C a ∧ f (L.hits z)) ↔ q) := by
  let L := Make.path G A
  let C := cap G s
  let w := (result G A co).proper
  let f := range L s r (U G s) (V G s) e k
  let q := frontier s r e k ∨ ∃ x,sat G x
  have i : (∃ p,L.Fits p C ∧ f p) → q := fun ⟨_,h,j⟩ => no G A co d h j
  have j : q → ∃ p z,Physical L p C z ∧ f p := yes G A co d
  have l : (∃ p z,Physical L p C z ∧ f p) →
      ∃ z a,w.input.Run b C z ∧ w.input.Places b z C a ∧ f (L.hits z) := by
    rintro ⟨p,a,c,h⟩
    obtain ⟨u,v⟩ := c.execute w b
    exact ⟨_,_,u,v,by rw [show L.hits (L.retain p)=p from w.hits_retain p];exact h⟩
  have o : (∃ z a,w.input.Run b C z ∧ w.input.Places b z C a ∧ f (L.hits z)) →
      ∃ z,w.input.Run b C z ∧ f (L.hits z) := fun ⟨z,_,u,_,h⟩ => ⟨z,u,h⟩
  have p : (∃ z,w.input.Run b C z ∧ f (L.hits z)) → ∃ p,L.Fits p C ∧ f p :=
    fun ⟨_,u,h⟩ => ⟨_,(w.optional_iff _).mp (Capsule.Board.weaker (w.project u)),h⟩
  exact ⟨⟨i,p ∘ o ∘ l ∘ j⟩,⟨i ∘ p ∘ o ∘ l,j⟩,⟨i ∘ p,o ∘ l ∘ j⟩,⟨i ∘ p ∘ o,l ∘ j⟩⟩

end Border

end

end Twin.Rays
