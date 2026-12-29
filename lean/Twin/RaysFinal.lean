import Twin.RaysMinimal

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
open Make

/-- One word for the whole relative interior of its cost region, including
the separate proportional-cost construction. Size and LP data are fixed.
An independent secondary test on the two open regions is in Border.all. -/
def theoremI (s : Spec) :=
  ∃ i j,∃ h : Tier s i j,∀ {v : ℕ} (G : Source v),
    let A : Start.Setup s (2*mass G) := ⟨i,j,h⟩
    let L := Make.path G A
    let C := cap G s
    let P := ∃ x,sat G x
    let m := U G s
    let n := V G s
    let y := fun l => (parts G A l:ℝ)
    Fintype.card (Start.Setup.Ix s (2*mass G) ⊕ (unitNet s (repeatAll s (formula G))).Id)
        ≤ quadratic s*(mass G)^2 ∧
    (∀ t,Axis.Alike s t → Result P t L C (Axis.aim t m n) y) ∧
    (∀ r, Axis.pays s r → ∀ e k,
      (∃ p,L.Fits p C ∧ Border.range L s r m n e k p) ↔
      Axis.frontier s r e k ∨ P)

theorem confirmed (s : Spec) (co : Nat.Coprime s.a s.b) : theoremI s := by
  obtain ⟨i,j,h⟩ := tiers s
  refine ⟨i,j,h,?_⟩
  intro v G
  let A : Start.Setup s (2*mass G) := ⟨i,j,h⟩
  exact ⟨(card G s).le.trans (square G s),fun _ => Axis.repriced G A co,
    fun _ d e k => (Border.all G A co d e k false).1⟩

def oneTwo (a b : ℕ) (h : 0<a) (g : 0<b) : Spec :=
  ⟨1,2,a,b,by decide,by decide,h,g⟩
theorem one_two (a b : ℕ) (h : 0<a) (g : 0<b) :
    theoremI (oneTwo a b h g) := confirmed _ (by change Nat.Coprime 1 2; decide)
theorem unit12 : theoremI Capsule.binary := one_two 1 1 (by decide) (by decide)
theorem size12 : theoremI (oneTwo 1 2 (by decide) (by decide)) :=
  one_two 1 2 (by decide) (by decide)

end

end Twin.Rays
