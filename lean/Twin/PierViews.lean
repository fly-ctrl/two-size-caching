import Twin.Cache

namespace Twin.Pier
open Finset

/-- Each event has a small integral date. Within one date use tie numbers. -/
structure Views (I : Type) [Fintype I] where
  num : Number I
  lo : I → ℕ
  hi : I → ℕ
  d : I → ℕ
  fee : I → ℕ

namespace Views
variable {I : Type} [Fintype I] (V : Views I)
def good (s : Spec) := ∀ i, V.lo i<V.hi i ∧ s.size (V.d i)
def tag (e : I × Bool) := if e.2 then V.hi e.1 else V.lo e.1
def raw : Line I := ⟨Rank.pos V.tag V.num.events,V.d⟩

def holds (z : ℕ) (i : I) := V.lo i≤z ∧ z<V.hi i
instance (z : ℕ) (i : I) : Decidable (V.holds z i) := by unfold holds; infer_instance
def used (x : I → Bool) (z : ℕ) :=
  ∑ i, if V.holds z i ∧ x i=true then V.d i else 0
def cut (z : ℕ) := (univ.filter (fun e => V.tag e≤z)).card
def saved (x : I → Bool) := ∑ i, if x i then V.fee i else 0
def total := V.saved fun _ => true

def straddles (V : Views I) (z : ℕ) (i : I) := V.raw.l i<z ∧ z≤V.raw.r i

variable {V} {s : Spec} {z u : ℕ}

theorem trace (h : V.good s) : V.raw.Word s := by
  refine ⟨fun i => Rank.lt V.tag V.num.events (i:=(i,false)) (j:=(i,true)) (h i).1,?_,
    Rank.inj V.tag V.num.events,fun i => (h i).2⟩
  intro e
  have f := Rank.bound V.tag V.num.events e
  rw [Fintype.card_prod,Fintype.card_bool] at f
  exact f

theorem position (V : Views I) (e : I × Bool) (z : ℕ) :
    V.raw.atTime e < V.cut z ↔ V.tag e≤z := by
  constructor
  · intro h
    by_contra b
    exact (not_le.mpr h) (card_le_card fun t g => mem_filter.mpr
      ⟨mem_univ t,Rank.lift _ _ ((mem_filter.mp g).2.trans_lt (lt_of_not_ge b))⟩)
  intro h
  apply card_lt_card
  constructor
  · intro t g
    apply mem_filter.mpr
    refine ⟨mem_univ t,le_trans ?_ h⟩
    by_contra a
    exact (not_le.mpr (mem_filter.mp g).2) (Rank.lift V.tag V.num.events (lt_of_not_ge a)).le
  intro g
  exact lt_irrefl _ (mem_filter.mp (g (mem_filter.mpr ⟨mem_univ e,h⟩))).2

theorem epoch (V : Views I) (z : ℕ) (i : I) :
    V.straddles (V.cut z) i ↔ V.holds z i := by
  unfold straddles Line.l Line.r holds
  rw [←not_lt (a:=V.raw.atTime _),position,position]
  simp [tag]

theorem sample {x : I → Bool} {C : ℕ} (a : V.raw.Fits x C) (z : ℕ) : V.used x z≤C := by
  by_cases d : V.cut z=0
  · have e (i : I) : ¬V.holds z i := by
      rw [←V.epoch]
      simp [straddles,d]
    simp [used,e]
  apply le_trans _ (a (V.cut z-1))
  apply sum_le_sum
  intro i _
  split
  next h =>
    have q := (V.epoch z i).mpr h.1
    unfold straddles at q
    rw [if_pos h.2,if_pos (show V.raw.active (V.cut z-1) i by unfold Line.active; omega)]
    exact le_rfl
  exact Nat.zero_le _

end Views

end Twin.Pier
