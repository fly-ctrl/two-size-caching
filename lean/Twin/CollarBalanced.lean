import Twin.CollarGap
import Twin.BinaryFold

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout
/- A restricted file has the first M labels of size a. Every remaining
label appears once in order on each side of the middle. -/

def half (W : Wire) := W.sizes.length/2

def restrictions (s : Spec) (W : Wire) :=
  W.sizes.length=2*half W ∧ W.trace.length=4*half W ∧
  (∀ i : Fin W.sizes.length,cell W.sizes i.val=if i.val<half W then s.a else s.b) ∧
  (∀ j : Fin (half W),cell W.trace j.val=half W+j.val ∧
    cell W.trace (3*half W+j.val)=half W+j.val) ∧
  ∀ t : Fin (W.trace.length-1),cell W.trace t.val≠cell W.trace (t.val+1)

variable {I : Type} [Fintype I] {L : Line I} (s : Spec) (a : Page L)
  (d : Number I)

def labels (d : Number I) : Number (Obj I) := d.sum (Number.fin _)
def raw := Wire.encode (word a s).input (labels d)

theorem size_count : (raw s a d).sizes.length=2*Fintype.card I :=
  (Wire.length_sizes (word a s).input (labels d)).symm.trans dimensions

theorem events_count : (raw s a d).trace.length=4*Fintype.card I := by
  change (List.ofFn (fun t => (labels d).code ((word a s).input.req t))).length=_
  rw [List.length_ofFn]
  change Fintype.card (Obj I)*2=_
  rw [dimensions]
  omega

theorem halves : half (raw s a d)=Fintype.card I := by
  rw [half,size_count]
  omega

theorem label_size (i : Fin (Fintype.card (Obj I))) :
    (wrap s L).size ((labels d).bij.symm i)=if i.val<Fintype.card I then s.a else s.b := by
  obtain ⟨j,rfl⟩ := (labels d).bij.surjective i
  rw [Equiv.symm_apply_apply]
  change _ = if (labels d).code j < _ then _ else _
  rcases j with j|j
  · exact (if_pos (d.bound j) : (if d.code j<Fintype.card I then s.a else s.b)=_).symm
  exact (if_neg (Nat.not_lt.mpr (Nat.le_add_right (Fintype.card I) j.val)) :
    (if Fintype.card I+j.val<Fintype.card I then s.a else s.b)=_).symm

theorem tuple (j : Big I) (b) :
    cell (raw s a d).trace (tick L (.inr j,b))=Fintype.card I+j.val := by
  let w := word a s
  change cell (List.ofFn (fun t => (labels d).code (w.req t))) (w.slot (.inr j,b)).val=_
  rw [cell_of,w.req_slot]
  rfl

end Twin.Collar
