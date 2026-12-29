import Twin.TallyRise

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

/-- Data for one priced word. No satisfying assignment is needed. -/
structure Priced (R : Type) where
  Id : Type
  enum : Fintype Id
  line : Line Id
  price : ℕ
  units : Id → R

attribute [instance] Priced.enum
abbrev Sheet := Priced ℝ

namespace Sheet

def join (a b : Sheet) : Sheet where
  Id := a.Id ⊕ b.Id
  enum := inferInstance
  line := seq a.line b.line
  price := a.price+b.price
  units := Sum.elim a.units b.units

def whole (a : Sheet) (s : Spec) (r : ℕ) := a.price-Gap.least s*r
def count (a : Sheet) := Fintype.card a.Id

theorem width (a b : Sheet) : (join a b).count=a.count+b.count := by
  change Fintype.card (a.Id ⊕ b.Id) = _
  exact Fintype.card_sum
end Sheet

structure Stock (a : Sheet) (s : Spec) (C r : ℕ) : Prop where
  cert : Cert a.line s C a.price a.units
  fee : sumFee s a.price
  budget : Gap.least s*r≤a.price
  no : ∀ p,a.line.Fits p C → a.line.value s p≤a.whole s r ∧
       Blow s (a.whole s r-a.line.value s p)
  yes : ∀ d,d≤r → d<s.ca*s.cb → Blow s d →
        ∃ u,u+d=a.whole s r ∧ holds a.line s C u

variable {a b : Sheet}

theorem agreement (b : Stock a s C r) :
    a.whole s r+Gap.least s*r=a.price := Nat.sub_add_cancel b.budget

theorem compound (p : I⊕J → Bool) :
    (seq L M).value s p=L.value s (p ∘ Sum.inl)+M.value s (p ∘ Sum.inr) := by
  have e : p=Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) := by funext i;cases i <;> rfl
  exact (congrArg (Line.value (seq L M) s) e).trans (seq_value ..)

end
end Twin.Tally
