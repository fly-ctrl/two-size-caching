import Twin.SeamService

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

structure LastLP (L : Line I) (C n d : ℕ) (x : I → ℝ) : Prop where
  ok : L.forcedLP C x
  limit : back L n x+d≤C
  event : ∀ e,n≤L.atTime e → L.serveFrac x e+d≤C

structure FirstLP (M : Line J) (C m d : ℕ) (y : J → ℝ) : Prop where
  ok : M.forcedLP C y
  limit : front M m y≤d
  event : ∀ f,M.atTime f<m → M.serveFrac y f≤d

namespace Joint
variable (h : Joint s L M n m) {x : I → ℝ} {y : J → ℝ} {d : ℕ}
include h

theorem feasible (a : LastLP L C n d x) (b : FirstLP M C m d y) :
    (merge L M n m).forcedLP C (Sum.elim x y) := by
  constructor
  · rintro (i|j)
    · exact a.ok.1 i
    exact b.ok.1 j
  rintro ⟨i|j,u⟩
  · rw [show (Sum.inl i,u)=inL J (i,u) from rfl,h.serve_left]
    split
    next p => exact (add_le_add le_rfl b.limit).trans (a.event _ p)
    rw [add_zero]
    exact a.ok.2 _
  rw [show (Sum.inr j,u)=inR I (j,u) from rfl,h.serve_right]
  split
  next p => exact (add_le_add le_rfl (b.event _ p)).trans a.limit
  rw [zero_add]
  exact b.ok.2 _

theorem joined {X Y : ℕ} (a : LastLP L C n d x) (b : FirstLP M C m d y)
    (p : L.opt s (L.LP C) X x) (q : M.opt s (M.LP C) Y y) :
    let A := merge L M n m
    A.opt s (A.LP C) (X+Y) (Sum.elim x y) ∧
    A.opt s (A.forcedLP C) (X+Y) (Sum.elim x y) := by
  have legal := h.feasible a b
  have gap := Mist.relax h.word legal
  suffices g : (merge L M n m).opt s ((merge L M n m).LP C) (X+Y) (Sum.elim x y) from
    ⟨g,Mist.vertex_under h.word legal g⟩
  refine ⟨⟨gap,?_⟩,?_,?_⟩
  · intro u v g f eq
    obtain ⟨l,r⟩ := h.pull g
    obtain ⟨t,z⟩ := h.pull f
    have i := p.1.2 _ _ l t (fun k => eq (.inl k))
    have j := q.1.2 _ _ r z (fun k => eq (.inr k))
    funext k
    rcases k with k|k
    · exact congrFun i k
    exact congrFun j k
  · rw [profit_add,Nat.cast_add]
    exact congrArg₂ _ p.2.1 q.2.1
  intro u g
  obtain ⟨l,r⟩ := h.pull g
  rw [profit_add,Nat.cast_add]
  exact add_le_add (p.2.2 _ l) (q.2.2 _ r)
end Joint

end
end Twin.Seam

