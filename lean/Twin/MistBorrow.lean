import Twin.MistRange

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

open Pier
variable {A : Capsule.Board} {s : Spec} {w T C : ℕ} {x : Vector A.N}
    (h : A.N.Good s w 0 T)

include h in
theorem borrow (p : Screen A x) (e : A.N.Id × Bool) :
    (A.print s w).raw.serveFrac x e ≤ amount A w x (checkpoint A w e) := by
  classical
  let L := (A.print s w).raw
  let term := fun i => if covers A w (checkpoint A w e) i then x i else 0
  have ordinary (i) : (if L.active (L.atTime e) i then x i else 0) ≤ term i := by
    dsimp only [term]
    split
    next m => exact (if_pos (covered m)).symm.le
    split
    · exact (p.box i).1
    exact le_rfl
  unfold Line.serveFrac
  change _ ≤ ∑ i,term i
  have a : term e.1=x e.1 := if_pos (owner h e)
  by_cases m : x e.1=(A.N.job e.1).d
  · apply sum_le_sum
    intro i _
    split
    next z =>
      subst i
      exact (a.trans m).symm.le
    exact ordinary i
  obtain ⟨j,g,d,v,q⟩ := sponsor (s:=s) (w:=w) p e m
  have js : term j=x j := by
    apply if_pos
    simpa only [covers,Capsule.Board.lo,Capsule.Board.hi,d] using owner h e
  rw [← Equiv.sum_comp (Equiv.swap e.1 j) term]
  apply sum_le_sum
  intro i _
  by_cases t : i=e.1
  · subst i
    rw [if_pos rfl,Equiv.swap_apply_left,js,v,d]
    exact le_rfl
  rw [if_neg t]
  by_cases r : i=j
  · subst i
    rw [if_neg q,Equiv.swap_apply_right,a]
    exact (p.box e.1).1
  rw [Equiv.swap_apply_of_ne_of_ne t r]
  exact ordinary i

include h in
theorem legal (p : Screen A x) (m : Saturated A.N x C 0 T) :
    (A.print s w).raw.forcedLP C x :=
  ⟨p.box,fun e => (borrow h p e).trans (measured h m p _)⟩

theorem relax {I} [Fintype I] {L : Line I} {f : I → ℝ} (a : L.Word s)
    (m : L.forcedLP C f) : L.LP C f := by
  classical
  refine ⟨m.1,?_⟩
  intro t
  by_cases lt : t<Line.length I
  · obtain ⟨e,rfl,_⟩ := a.covers t lt
    apply le_trans _ (m.2 e)
    apply sum_le_sum
    intro i _
    by_cases g : i=e.1
    · rw [if_pos g]
      split
      · exact (m.1 i).2
      exact Nat.cast_nonneg _
    exact (if_neg g).symm.le
  have u (i) : ¬L.active t i := fun p => lt (p.2.trans (a.bound (i,true)))
  simp [Line.cut,u]

end
end Twin.Mist

