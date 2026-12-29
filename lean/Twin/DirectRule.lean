import Twin.CellHistory

namespace Twin.Direct
open Finset

/-! Direct mapping with unit objects. Rejecting a hit does not release
the obligation to serve both requests at the assigned line. -/

def unit : Spec := ⟨1,2,1,1,by decide,by decide,by decide,by decide⟩
variable {I : Type} [Fintype I] {L : Line I} {c : ℕ}

structure Page (L : Line I) : Prop where
  order : L.Word unit
  size : ∀ i,L.size i=1

def check (L : Line I) (p : I → Bool) (d : I → Fin c) :=
  ∀ i, p i=true → ∀ j b, L.l i < L.atTime (j,b) → L.atTime (j,b) < L.r i → d i≠d j

def yieldOf (p : I → Bool) := (univ.filter (fun i => p i=true)).card

theorem fee (n : ℕ) : unit.fee n = 1 := by
  unfold Spec.fee
  split <;> rfl

theorem value (L : Line I) (p : I → Bool) : L.value unit p = yieldOf p := by
  simp [Line.value,yieldOf,fee]

theorem fees (L : Line I) : L.allFees unit = Fintype.card I := by
  change (∑ i, unit.fee (L.size i)) = Fintype.card I
  simp [fee]

variable (a : Page L) {x : Inventory I} {addr : I → ℕ}
namespace Page

theorem need (i : I) (b) : a.order.input.needs true x (a.order.slot (i,b)) i :=
  .inl ⟨rfl,(a.order.req_slot i b).symm⟩

theorem bounded (r : a.order.input.Places true x c addr) (i : I) : addr i<c := by
  have h : addr i+L.size i≤c := (r.1 _ _ (a.need i false)).2
  rw [a.size] at h
  exact h

theorem read (u : a.order.input.Run true c x) (r : a.order.input.Places true x c addr) :
    check L (L.hits x) (fun i => ⟨addr i,a.bounded r i⟩) := by
  intro i e j b l h z
  have ne : i≠j := by
    rintro rfl
    cases b
    · exact lt_irrefl _ l
    exact lt_irrefl _ h
  have w : a.order.input.needs true x (a.order.slot (j,b)) i :=
    .inr (a.order.persist u i e _ ⟨l.le,h⟩)
  have g : Apart (addr i) (L.size i) (addr j) (L.size j) :=
    r.2 _ _ _ ne w (a.need _ _)
  have v : addr i=addr j := congrArg Fin.val z
  rw [a.size,a.size] at g
  unfold Apart at g
  omega
end Page

end Twin.Direct
