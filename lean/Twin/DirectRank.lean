import Twin.DirectExecute

namespace Twin.Direct
open Finset

variable {I : Type} [Fintype I] {L : Line I} {c z : ℕ}

theorem Page.static (a : Page L) (hz : z ≤ 2*Fintype.card I) :
    a.order.input.Static unit true c (2*Fintype.card I-z) ↔
      ∃ p, ∃ d : I → Fin c, check L p d ∧ z ≤ yieldOf p := by
  constructor
  · rintro ⟨x,d,u,r,g⟩
    refine ⟨L.hits x,_,a.read u r,?_⟩
    have e := a.order.bill u
    rw [value,fees] at e
    omega
  rintro ⟨p,d,u,g⟩
  obtain ⟨m,f⟩ := a.execute u
  refine ⟨_,_,m,f,?_⟩
  have e := a.order.bill m
  rw [a.order.hits_retain,value,fees] at e
  omega

/-- Integer event keys followed by a fixed tie order. -/
structure Trace (I : Type) [Fintype I] where
  stamp : I × Bool → ℕ
  number : Number I
  positive : ∀ i,stamp (i,false)<stamp (i,true)

namespace Trace
variable (T : Trace I)
def line : Line I := ⟨Rank.pos T.stamp T.number.events,fun _ => 1⟩

theorem earlier {e f} (u : T.stamp e<T.stamp f) :
    T.line.atTime e < T.line.atTime f :=
  Rank.lt _ _ u

theorem weak {e f} (u : T.line.atTime e<T.line.atTime f) :
    T.stamp e ≤ T.stamp f := le_of_not_gt (fun h => not_lt_of_ge (T.earlier h).le u)

theorem page : Page T.line := by
  refine ⟨⟨fun i => T.earlier (T.positive i),?_,Rank.inj _ _,fun i => .inl rfl⟩,fun _ => rfl⟩
  intro e
  simpa [Line.length,line] using Rank.bound T.stamp T.number.events e

theorem sees {p : I → Bool} {d : I → Fin c} (h : check T.line p d)
    {i} (q : p i=true) {j} (b) (l : T.stamp (i,false) < T.stamp (j,b))
    (r : T.stamp (j,b) < T.stamp (i,true)) : d i≠d j :=
  h i q j b (T.earlier l) (T.earlier r)
end Trace

def enumBy (f : I → ℕ) (u : Function.Injective f) : Number I where
  code i := (univ.filter fun j => f j<f i).card
  bound i := by
    rw [←card_univ]
    exact card_lt_card (ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr
      ⟨i,mem_univ _,by simp⟩)
  unique := by
    have h (i j : I) (m : f i<f j) :
        (univ.filter fun k => f k<f i).card < (univ.filter fun k => f k<f j).card := by
      apply card_lt_card
      have su : (univ.filter fun k => f k < f i) ⊆ (univ.filter fun k => f k < f j) :=
        fun k g => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp g).2.trans m⟩
      exact (ssubset_iff_of_subset su).mpr ⟨i,by simp [m],by simp⟩
    intro i j z
    exact u (le_antisymm (le_of_not_gt fun l => (h j i l).ne z.symm)
      (le_of_not_gt fun l => (h i j l).ne z))

end Twin.Direct
