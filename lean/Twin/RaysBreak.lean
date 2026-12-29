import Twin.RaysFace

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

def tiePath (L : Line I) (s : Spec) (r : Bool) (C U V D : ℕ) :=
  ∃ p,L.Fits p C ∧ picked L s r U V D p

def tieStatic (L : Line I) (s : Spec) (r : Bool) (C U V D : ℕ) :=
  ∃ p a,Physical L p C a ∧ picked L s r U V D p

def tieWord (w : L.Word s) (r : Bool) (C U V D : ℕ) (b : Bool) :=
  ∃ z,w.input.Run b C z ∧ picked L s r U V D (L.hits z)

def tiePlaces (w : L.Word s) (r : Bool) (C U V D : ℕ) (b : Bool) :=
  ∃ z a,w.input.Run b C z ∧ w.input.Places b z C a ∧ picked L s r U V D (L.hits z)

include reg d in
theorem boundary (D) (b : Bool) :
    let w := (reg s (.self s)).word
    let q := limitCount P s r U V D
    (tiePath L s r C U V D ↔ q) ∧ (tieStatic L s r C U V D ↔ q) ∧
    (tieWord w r C U V D b ↔ q) ∧ (tiePlaces w r C U V D b ↔ q) := by
  let w := (reg s (.self s)).word
  let q := limitCount P s r U V D
  have a : tiePath L s r C U V D → q := fun ⟨_,h,t⟩ => upper_face reg d h D t
  have c : q → tieStatic L s r C U V D := lower_face reg d D
  have e : tieStatic L s r C U V D → tiePlaces w r C U V D b := by
    rintro ⟨p,u,h,t⟩
    obtain ⟨i,j⟩ := h.execute w b
    exact ⟨_,_,i,j,by rw [w.hits_retain];exact t⟩
  have g : tiePlaces w r C U V D b → tieWord w r C U V D b :=
    fun ⟨z,_,i,_,j⟩ => ⟨z,i,j⟩
  have l : tieWord w r C U V D b → tiePath L s r C U V D := by
    rintro ⟨z,h,t⟩
    exact ⟨_,(w.optional_iff _).mp (Capsule.Board.weaker (w.project h)),t⟩
  exact ⟨⟨a,l ∘ g ∘ e ∘ c⟩,⟨a ∘ l ∘ g ∘ e,c⟩,⟨a ∘ l,g ∘ e ∘ c⟩,⟨a ∘ l ∘ g,e ∘ c⟩⟩

end Axis

end

end Twin.Rays
