import Twin.SeamJoinLP

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
variable {p : I → Bool} {a : I → ℕ} {i j : I} {e : I × Bool}

def atEvent (L : Line I) (p : I → Bool) (e : I × Bool) (i : I) :=
  i=e.1 ∨ L.active (L.atTime e) i ∧ p i=true

structure Physical (L : Line I) (p : I → Bool) (C : ℕ) (a : I → ℕ) : Prop where
  cell : ∀ i,L.size i ∣ a i ∧ a i + L.size i≤C
  free : ∀ e i j,i≠j → atEvent L p e i → atEvent L p e j →
    Apart (a i) (L.size i) (a j) (L.size j)

omit [Fintype I] in
theorem present (g : atEvent L p e i) :
    L.l i ≤ L.atTime e ∧ L.atTime e ≤ L.r i ∨ i=e.1 :=
  g.symm.imp_left fun q => ⟨q.1.1,q.1.2.le⟩

theorem between (w : L.Word s) (g : atEvent L p e i) : L.covers i (L.atTime e) := by
  rcases present g with t|rfl
  · exact t
  rcases e with ⟨j,_|_⟩
  · exact ⟨le_rfl,(w.order j).le⟩
  exact ⟨(w.order j).le,le_rfl⟩

theorem at_slot (w : L.Word s) (p : I → Bool) (e i) :
    w.input.needs true (L.retain p) (w.slot e) i ↔ atEvent L p e i := by
  rcases e with ⟨j,b⟩
  change (true=true ∧ i=w.req (w.slot (j,b))) ∨
    L.retain p (L.atTime (j,b)+1) i = true ↔ _
  rw [w.req_slot]
  simp only [retain,atEvent,active,true_and]
  grind

theorem Physical.places (d : Physical L p C a) (w : L.Word s) (b : Bool) :
    w.input.Places b (L.retain p) C a := by
  refine ⟨fun _ i _ => d.cell i,?_⟩
  intro t i j ne u v
  obtain ⟨e,rfl⟩ := w.slot.surjective t
  apply d.free e i j ne
  · exact (at_slot w p e i).mp (u.imp_left fun u => ⟨rfl,u.2⟩)
  exact (at_slot w p e j).mp (v.imp_left fun u => ⟨rfl,u.2⟩)

theorem from_house {A : Capsule.Board} {w T} {q : A.N.Pick} {u : A.N.Id → ℕ}
    (h : A.N.Good s w 0 T) (d : Stored A C q u) :
    Physical (A.print s w).raw q C u := by
  refine ⟨d.cell,?_⟩
  intro e i j ne r t
  exact (Capsule.Board.places h d true).2 _ i j ne
    ((at_slot (Capsule.Board.word h) q e i).mpr r)
    ((at_slot (Capsule.Board.word h) q e j).mpr t)

end
end Twin.Seam

