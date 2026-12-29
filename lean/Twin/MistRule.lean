import Twin.MistJoint

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

/-- Which end measurements suffice to determine the copies of a block? -/
inductive Rule
  | frozen
  | either
  | pair
  | rear

def Rule.law (a : Rule) (X Y Z : Prop) :=
  match a with
  | .frozen => Z
  | .either => X ∨ Y → Z
  | .pair => X → Y → Z
  | .rear => X ∧ (Y → Z)

def Rule.combine (a b c : Rule) (need : Prop) :=
  ∀ P Q R S L M : Prop, a.law P Q L → b.law R S M →
    (L → P ∧ Q) → (M → R ∧ S) → (need → (Q ↔ R)) → c.law P S (L ∧ M)

theorem Rule.stable : combine frozen frozen frozen False := by
  unfold combine
  simp only [law]
  tauto

theorem Rule.wash : combine frozen either frozen True := by
  unfold combine
  simp only [law]
  tauto

theorem Rule.compare : combine pair either pair True := by
  unfold combine
  simp only [law]
  tauto

theorem Rule.test : combine frozen pair rear True := by
  unfold combine
  simp only [law]
  tauto

theorem Rule.more : combine rear rear rear True := by
  unfold combine
  simp only [law]
  tauto

theorem Rule.finish : combine rear frozen frozen True := by
  unfold combine
  simp only [law]
  tauto

variable {n : ℕ}

def zeroIn (N : Net) (f : Vector N) (t n : ℕ) :=
  ∀ r,r≤n → incoming N f t r=0
def zeroOut (N : Net) (f : Vector N) (t n : ℕ) :=
  ∀ r,r≤n → outgoing N f t r=0

def rigid (N : Net) (x : Vector N) (u w n : ℕ) (a : Rule) :=
  ∀ f,Delta N x f u w → a.law (zeroIn N f u n) (zeroOut N f w n) (f=0)

theorem vacant {N : Net} {f : Vector N} {u w : ℕ} (h : f=0) :
    zeroIn N f u n ∧ zeroOut N f w n := by
  subst f
  simp [zeroIn,zeroOut,incoming,outgoing]

def rows (N : Net) (x : Vector N) (u w n : ℕ) (V U : Row (n+3)) :=
  (∀ r,incoming N x u r≤pre V r) ∧
  (∀ r,r≤n → incoming N x u r=pre V r) ∧
  ∀ r,outgoing N x w r=pre U r

structure Tile (G : Capsule.Board) (x : Vector G.N) (C u w n : ℕ)
    (V U : Row (n+3)) (a : Rule) : Prop where
  box : Screen G x
  full : Saturated G.N x C u w
  line : rows G.N x u w n V U
  proof : rigid G.N x u w n a

abbrev units {N : Net} (x : N.Id → ℕ) : Vector N := fun i => (x i:ℝ)

theorem units_join {N M : Net} (x : N.Id → ℕ) (y : M.Id → ℕ) :
    units (N:=N.plus M) (Sum.elim x y) = Sum.elim (units (N:=N) x) (units (N:=M) y) := by
  funext i
  rcases i with i|j <;> rfl

structure Ink {s : Spec} (A : Block s (n+3)) (C : ℕ) (V U : Row (n+3)) (a : Rule) where
  fill : ∀ t,(A.out t).N.Id → ℕ
  done : ∀ t,Tile (A.out t) (units (fill t)) C t (t+A.duration) n V U a

end
end Twin.Mist
