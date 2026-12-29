import Twin.TallyReach

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

def payment (a : Sheet) (s : Spec) (W B : ℕ) :=
  ∃ z,B+z=2*a.line.allFees s ∧ priceSet s W z

namespace Money
variable (e : Money a s C W)
include e

theorem payments (b B) :
    (hitBill e.cert.word.input s b C B ↔ payment a s W B) ∧
    (stayBill e.cert.word.input s b C B ↔ payment a s W B) ∧
    (Seam.Outcome.realizes e.cert.word C B ↔ payment a s W B) := by
  have h (m : hitBill e.cert.word.input s b C B) : payment a s W B := by
    obtain ⟨z,t,d⟩ := costing e.cert.word m
    exact ⟨z,d,(e.amounts z).1.mp t⟩
  have g (m : stayBill e.cert.word.input s b C B) :
      hitBill e.cert.word.input s b C B := by
    obtain ⟨y,_,u,_,k⟩ := m
    exact ⟨_,u,k⟩
  have u (m : Seam.Outcome.realizes e.cert.word C B) :
      stayBill e.cert.word.input s b C B := by
    obtain ⟨y,d,w,k⟩ := m
    exact ⟨y,d,(w b).1,(w b).2,k⟩
  have l (m : payment a s W B) : Seam.Outcome.realizes e.cert.word C B := by
    obtain ⟨z,o,r⟩ := m
    have i := (e.execution r).2
    rwa [show a.line.budget s z=B by unfold Line.budget;omega] at i
  exact ⟨⟨h,g ∘ u ∘ l⟩,⟨h ∘ g,u ∘ l⟩,⟨h ∘ g ∘ u,l⟩⟩

end Money

end
end Twin.Tally

