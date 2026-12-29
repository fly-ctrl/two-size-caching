import Twin.CollarBalanced

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout
variable {I : Type} [Fintype I] {L : Line I} (s : Spec) (a : Page L)
  (d : Number I)

theorem printed (h : ∀ i,L.l i+1<L.r i) :
    restrictions s (raw s a d) := by
  have r : ∀ i,(wrap s L).l i+1<(wrap s L).r i := by
    rintro (i|j)
    · have := h i
      change Fintype.card I + L.l i+1 < Fintype.card I + L.r i
      omega
    change 0+j.val+1<3*Fintype.card I+j.val
    omega
  rw [restrictions,halves]
  refine ⟨size_count _ _ _,events_count _ _ _,?_,?_,?_⟩
  · intro i
    have u : (raw s a d).sizes.length = Fintype.card (Obj I) := (Wire.length_sizes _ _).symm
    let j := i.cast u
    change cell (List.ofFn (fun x => (wrap s L).size ((labels d).bij.symm x))) j.val=_
    rw [cell_of]
    exact label_size s d j
  · intro j
    have l := tuple s a d j false
    change cell _ (0+j.val)=_ at l
    rw [zero_add] at l
    exact ⟨l,tuple s a d j true⟩
  intro t
  have g : t.val<4*Fintype.card I-1 := by
    have := events_count s a d
    omega
  let w := word a s
  have m : w.input.len=4*Fintype.card I := by
    change Fintype.card (Obj I)*2=_
    rw [dimensions];omega
  let i : Fin w.input.len := ⟨t.val,by omega⟩
  let j : Fin w.input.len := ⟨t.val+1,by omega⟩
  let f := fun u => (labels d).code (w.input.req u)
  change cell (List.ofFn f) i.val ≠ cell (List.ofFn f) j.val
  rw [cell_of,cell_of]
  exact fun e => spaced w r i j rfl ((labels d).unique e)

end Twin.Collar
