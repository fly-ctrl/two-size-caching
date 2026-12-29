import Twin.PaceCoded

namespace Twin.Pace
open Finset Poly
noncomputable section

/-- Uniformly generated two-layer systems.
A single label is checked locally. Across tests see two different
columns in one row; step tests see any entries in consecutive rows. -/
structure Scheme where
  lanes : ℕ
  labels : ℕ
  steps : ℕ
  localTest : ℕ → ℕ → ℕ → Prop
  across : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  step : ℕ → ℕ → ℕ → ℕ → ℕ → Prop

namespace Scheme
variable (A : Scheme)
abbrev Form := ℕ → Fin A.lanes → ℕ

def Valid (z : A.Form) :=
  (∀ t, t≤A.steps → ∀ i, z t i<A.labels ∧ A.localTest t i (z t i)) ∧
  (∀ t, t≤A.steps → ∀ i j : Fin A.lanes, i≠j → A.across t i (z t i) j (z t j)) ∧
  ∀ t, t<A.steps → ∀ i j : Fin A.lanes, A.step t i (z t i) j (z (t+1) j)

def yes := ∃ z, A.Valid z

abbrev Key := Fin (A.steps+1) × Fin A.lanes × Fin A.labels
def size := (A.steps+1)*(A.lanes*A.labels)

def idx : A.Key ≃ Fin A.size :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

abbrev street := Fin A.size
def layer (p : A.street) := (A.idx.symm p).1.val
def lane (p : A.street) := (A.idx.symm p).2.1
def symbol (p : A.street) := (A.idx.symm p).2.2.val

def node (p : A.street) := A.localTest (A.layer p) (A.lane p) (A.symbol p)

def testPair (p q : A.street) :=
  A.node p ∧
    (A.layer p=A.layer q → A.across (A.layer p) (A.lane p) (A.symbol p)
      (A.lane q) (A.symbol q)) ∧
    (A.layer p+1=A.layer q → A.step (A.layer p) (A.lane p) (A.symbol p)
      (A.lane q) (A.symbol q))

open Classical in
def graph : Chain A.lanes A.size :=
  ⟨A.layer,A.lane,fun p q => decide (A.testPair p q ∧ A.testPair q p)⟩

theorem link (p q : A.street) :
    A.graph.link p q=true ↔ A.testPair p q ∧ A.testPair q p := by
  change A.graph.edge (min p q) (max p q)=true ↔ _
  simp only [graph,decide_eq_true_eq]
  rcases le_total p q with e|e
  · rw [min_eq_left e,max_eq_right e]
  rw [min_eq_right e,max_eq_left e,and_comm]

theorem layer_eq (p : A.street) : A.layer p=p.val/(A.lanes*A.labels) := rfl
theorem lane_eq (p : A.street) :
    (A.lane p).val=p.val%(A.lanes*A.labels)/A.labels := rfl
theorem symbol_eq (p : A.street) :
    A.symbol p=p.val%(A.lanes*A.labels)%A.labels := rfl
end Scheme

end
end Twin.Pace
