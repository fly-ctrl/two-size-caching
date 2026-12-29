import Twin.Law
import Twin.ForcedLP

/-! Translation of both service policies to finite interval matrices. -/
namespace Twin.Line
noncomputable section
open Classical
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} (a : L.Word s)
include a

def relax (L : Line I) (forced : Bool) (C : ℕ) (f : I → ℝ) :=
  if forced then L.forcedLP C f else L.LP C f

def Word.current (t : ℕ) := if h : t < length I then L.size (a.req ⟨t,h⟩) else 0

theorem Word.at_event (e : I × Bool) : a.current (L.atTime e) = L.size e.1 := by
  rcases e with ⟨i,b⟩
  rw [current,dif_pos (a.bound (i,b))]
  exact congrArg L.size (a.req_slot i b)

def Word.board (f : Bool) (C : ℕ) : Board I (length I) where
  l i := ⟨L.l i + (if f then 1 else 0),by
    have z : L.l i < length I := a.bound (i,false)
    split <;> omega⟩
  r i := ⟨L.r i, Nat.lt_succ_of_lt (a.bound (i,true))⟩
  forward i := by
    apply Fin.mk_le_mk.mpr
    have := a.order i
    split <;> omega
  d := L.size
  c t := C - (if f then a.current t else 0)

theorem Word.strict (i : I) (e : I × Bool) :
    (L.l i + 1 ≤ L.atTime e ∧ L.atTime e < L.r i) ↔ i ≠ e.1 ∧ L.active (L.atTime e) i := by
  have left : L.l i = L.atTime e → i = e.1 := fun h => congrArg Prod.fst (a.unique h)
  rcases e with ⟨j,b⟩
  change _ ↔ i ≠ j ∧ _
  unfold active
  constructor
  · rintro ⟨g,h⟩
    refine ⟨?_,by omega,h⟩
    rintro rfl
    cases b
    · change L.l i + 1 ≤ L.l i at g
      omega
    · exact lt_irrefl _ h
  · rintro ⟨z,l,h⟩
    have q : L.l i ≠ L.atTime (j,b) := fun x => z (left x)
    exact ⟨by omega,h⟩

theorem Word.charge (C : ℕ) (x : I → ℝ) (e : I × Bool) :
    L.serveFrac x e = (a.board true C).total x (L.atTime e) + L.size e.1 := by
  calc
    _ = (a.board true C).total x (L.atTime e) +
        ∑ j, (if j = e.1 then (L.size j:ℝ) else 0) := by
      rw [Board.total, serveFrac,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have j : (a.board true C).onRow (L.atTime e) i ↔ i ≠ e.1 ∧ L.active (L.atTime e) i :=
        a.strict i e
      simp only [j]
      by_cases z : i = e.1 <;> simp [z]
    _ = _ := by simp

theorem Word.clear (C : ℕ) (x : I → ℝ) (t : ℕ) (h : length I ≤ t) :
    (a.board true C).total x t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have r : t ≥ (a.board true C).r i := le_trans
    (Nat.le_of_lt (show L.r i < length I from a.bound (i,true))) h
  rw [if_neg (fun p => not_lt.mpr r p.2)]

theorem Word.page_le (C : ℕ) (x : I → ℝ) (h : L.forcedLP C x) (i : I) :
    L.size i ≤ C := by
  have e := h.2 (i,false)
  rw [a.charge C] at e
  have t : 0 ≤ (a.board true C).total x (L.l i) := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact (h.1 j).1
    · rfl
  exact Nat.cast_le (α:=ℝ) |>.mp (le_trans (le_add_of_nonneg_left t) e)

theorem Word.support {C : ℕ} (f : Bool)
    (x : I → ℝ) (room : f → ∀ i, L.size i ≤ C) :
    L.relax f C x ↔ (a.board f C).okay x := by
  cases f
  · simp [relax, LP,Board.okay,Board.box,Board.total,board,Board.onRow,active,box,cut]
  · change L.forcedLP C x ↔ _
    constructor
    · rintro ⟨b,g⟩
      refine ⟨b,fun t => ?_⟩
      by_cases h : t < length I
      · obtain ⟨e,rfl,_⟩ := a.covers t h
        specialize g e
        rw [a.charge C] at g
        change _ ≤ ((C - a.current (L.atTime e) : ℕ):ℝ)
        rw [a.at_event,Nat.cast_sub (room rfl e.1)]
        exact le_sub_iff_add_le.mpr g
      rw [a.clear C x t (le_of_not_gt h)]
      exact Nat.cast_nonneg _
    · rintro ⟨b,g⟩
      refine ⟨b,fun e => ?_⟩
      specialize g (L.atTime e)
      change _ ≤ ((C - a.current (L.atTime e) : ℕ):ℝ) at g
      rw [a.at_event,Nat.cast_sub (room rfl e.1)] at g
      rw [a.charge C]
      exact le_sub_iff_add_le.mp g

end
end Twin.Line
