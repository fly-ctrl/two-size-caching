import Twin.PaceClass

namespace Twin.Pace
open Finset Poly
noncomputable section

/-- The mandatory load of an object may be positive even when its
retention interval has ended. -/
structure Slab where
  legal : Prop
  n : ℕ
  c : ℕ
  T : ℕ
  goal : ℕ
  profit : ℕ → ℕ
  load : ℕ → ℕ → Bool → ℕ
  live : ℕ → ℕ → Prop

namespace Slab
variable (A : Slab)

abbrev Job := Fin A.n
abbrev Pick := A.Job → Bool
def Fits (p : A.Pick) :=
  ∀ t : Fin A.T, (∑ j, A.load t.val j.val (p j)) ≤ A.c
def value (p : A.Pick) := ∑ j, if p j then A.profit j.val else 0
def yes := A.legal ∧ ∃ p : A.Pick, A.goal≤A.value p ∧ A.Fits p
def atGrid {D : Type} (G : Grid D) (x : D) (live : ℕ → ℕ → Prop) : Slab :=
  ⟨G.legal x,G.width x,G.cap x,G.slots x,G.target x,G.profit x,G.load x,live⟩
theorem grid_iff {D : Type} (G : Grid D) (x : D) (h : ℕ → ℕ → Prop) :
    G.yes x ↔ (atGrid G x h).yes := Iff.rfl

structure Geometry where
  start : A.Job → ℕ
  stop : A.Job → ℕ
  lt : ∀ j, start j < stop j
  ending : ∀ j, stop j ≤ A.T
  interval : ∀ t j, A.live t j.val ↔ start j ≤ t ∧ t < stop j
  mono : ∀ t (j : A.Job), A.load t j.val false ≤ A.load t j.val true
  off : ∀ t (j : A.Job), ¬A.live t j.val → A.load t j.val false = A.load t j.val true
  on : ∀ t (j : A.Job), A.live t j.val → 0 < A.load t j.val true

def opens (t j : ℕ) := A.live t j ∧ (t=0 ∨ ¬A.live (t-1) j)

variable {A}
namespace Geometry
variable (g : A.Geometry)
theorem left (j : A.Job) : g.start j<A.T := (g.lt j).trans_le (g.ending j)
theorem first (j : A.Job) : A.live (g.start j) j.val :=
  (g.interval _ _).mpr ⟨le_rfl,g.lt _⟩

theorem opening (t : ℕ) (j : A.Job) : A.opens t j.val ↔ t=g.start j := by
  have := g.lt j
  simp only [opens,g.interval]
  omega

include g in
theorem before (t : ℕ) (j : A.Job) (e : A.live t j.val) : t<A.T :=
  ((g.interval _ _).mp e).2.trans_le (g.ending _)
end Geometry

end Slab

end
end Twin.Pace

