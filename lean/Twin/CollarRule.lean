import Twin.DirectGraph
import Twin.CapsuleArea

namespace Twin.Collar
open Finset Direct

/- A forced load takes a fixed address even when no future hit is requested. -/
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {C : ℕ}
  {x : Inventory I} {d : I → ℕ} {p : I → Bool}

def Valid (L : Line I) (p : I → Bool) (d : I → ℕ) (C : ℕ) :=
  (∀ i, L.size i ∣ d i ∧ d i + L.size i ≤ C) ∧
    ∀ i, p i=true → ∀ j b, L.l i<L.atTime (j,b) → L.atTime (j,b)<L.r i →
      Apart (d i) (L.size i) (d j) (L.size j)

variable (w : L.Word s)

theorem project (u : w.input.Run true C x) (f : w.input.Places true x C d) :
    Valid L (L.hits x) d C := by
  have serve (i b) : w.input.needs true x (w.slot (i,b)) i :=
    .inl ⟨rfl,(w.req_slot i b).symm⟩
  refine ⟨fun i => f.1 _ _ (serve i false),?_⟩
  intro i h j b l r
  have ne : i≠j := by
    rintro rfl
    cases b
    · exact lt_irrefl _ l
    exact lt_irrefl _ r
  have z : w.input.needs true x (w.slot (j,b)) i := .inr (w.persist u i h _ ⟨l.le,r⟩)
  exact f.2 _ _ _ ne z (serve _ _)

include w
theorem separate (v : Valid L p d C) {i j : I} (z : i≠j)
    (a : p i=true) (b : p j=true) (l : L.l i < L.r j) (r : L.l j < L.r i) :
    Apart (d i) (L.size i) (d j) (L.size j) := by
  rcases lt_trichotomy (L.l i) (L.l j) with h|h|h
  · exact v.2 i a j false h r
  · exact (z (congrArg Prod.fst (w.unique
      (show L.atTime (i,false)=L.atTime (j,false) from h)))).elim
  exact (v.2 j b i false h l).symm

theorem witness (v : Valid L p d C) {i j : I} (z : i≠j) (a : p i=true)
    {t} (g : L.covers i t) (q : t=L.l j ∨ t=L.r j) :
    Apart (d i) (L.size i) (d j) (L.size j) := by
  have hit (b : Bool) (e : t=L.atTime (j,b)) :
      Apart (d i) (L.size i) (d j) (L.size j) := by
    subst t
    have ll : L.l i ≠ L.atTime (j,b) := fun h => z
      (congrArg Prod.fst (w.unique (show L.atTime (i,false)=_ from h)))
    have rr : L.atTime (j,b) ≠ L.r i := fun h => z
      (congrArg Prod.fst (w.unique (show L.atTime (j,b)=L.atTime (i,true) from h)).symm)
    exact v.2 i a j b (lt_of_le_of_ne g.1 ll) (lt_of_le_of_ne g.2 rr)
  exact q.elim (hit false) (hit true)

end Twin.Collar
