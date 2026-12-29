import Twin.CapsuleNear
import Twin.ForcedLP

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

abbrev Vector (N : Net) := N.Id → ℝ
def incoming (N : Net) (x : Vector N) (t r : ℕ) :=
  ∑ i, if (N.job i).l=t ∧ (N.job i).i≤r then x i else 0
def outgoing (N : Net) (x : Vector N) (t r : ℕ) :=
  ∑ i, if (N.job i).r=t ∧ (N.job i).j≤r then x i else 0

structure Saturated (N : Net) (x : Vector N) (C u v : ℕ) : Prop where
  daily : ∀ t,u≤t → t<v → N.across x t=C
  swing : ∀ t,u<t → t<v → ∀ r,incoming N x t r≤outgoing N x t r

structure Screen (G : Capsule.Board) (x : Vector G.N) : Prop where
  box : ∀ i,0≤x i ∧ x i≤(G.N.job i).d
  lead : ∀ i,x i ≠ (G.N.job i).d → G.lead i=false ∧
    ∃ j,G.lead j=true ∧ G.N.job j=G.N.job i ∧ x j=(G.N.job j).d

structure Delta (N : Net) (x f : Vector N) (u v : ℕ) : Prop where
  fixed : ∀ i,x i=0 ∨ x i=(N.job i).d → f i=0
  tie : ∀ t,u<t → t<v → ∀ r,incoming N x t r=outgoing N x t r →
    incoming N f t r=outgoing N f t r

variable {N M : Net} {s : Spec} {C w u v : ℕ}
    {G H : Capsule.Board} {x : Vector G.N} {y : Vector H.N}

theorem Screen.add (a : Screen G x) (b : Screen H y) :
    Screen (G.plus H) (Sum.elim x y) := by
  constructor
  · rintro (i|j)
    · exact a.box i
    exact b.box j
  rintro (i|i) g
  · obtain ⟨l,j,h,e,p⟩ := a.lead i g
    exact ⟨l,.inl j,h,e,p⟩
  obtain ⟨l,j,h,e,p⟩ := b.lead i g
  exact ⟨l,.inr j,h,e,p⟩

theorem no_in (h : N.Good s w u v) (x : Vector N) (t r) (a : t<u ∨ v≤t) :
    incoming N x t r=0 := by
  apply sum_eq_zero
  intro i _
  have := h.bounds i
  split <;> first | rfl | omega

theorem no_out (h : N.Good s w u v) (x : Vector N) (t r) (a : t≤u ∨ v<t) :
    outgoing N x t r=0 := by
  apply sum_eq_zero
  intro i _
  have := h.bounds i
  split <;> first | rfl | omega

theorem blank (h : N.Good s w u v) (x : Vector N) (t) (a : t<u ∨ v≤t) :
    N.across x t=0 := by
  apply sum_eq_zero
  intro i _
  have := h.bounds i
  split <;> first | rfl | omega

theorem stack_in (N M : Net) (x : Vector (N.plus M)) (t r) :
    incoming (N.plus M) x t r = incoming N (x ∘ Sum.inl) t r+
      incoming M (x ∘ Sum.inr) t r := by
  change (∑ i : N.Id ⊕ M.Id, if ((N.plus M).job i).l=t ∧ ((N.plus M).job i).i≤r then x i else 0)=_
  rw [Fintype.sum_sum_type]
  rfl

theorem stack_out (N M : Net) (x : Vector (N.plus M)) (t r) :
    outgoing (N.plus M) x t r = outgoing N (x ∘ Sum.inl) t r+
      outgoing M (x ∘ Sum.inr) t r := by
  change (∑ i : N.Id ⊕ M.Id, if ((N.plus M).job i).r=t ∧ ((N.plus M).job i).j≤r then x i else 0)=_
  rw [Fintype.sum_sum_type]
  rfl

theorem stack (N M : Net) (x : Vector (N.plus M)) (t) :
    (N.plus M).across x t = N.across (x ∘ Sum.inl) t+
      M.across (x ∘ Sum.inr) t := by
  change (∑ i : N.Id ⊕ M.Id, if ((N.plus M).job i).l≤t ∧ t<((N.plus M).job i).r then x i else 0)=_
  rw [Fintype.sum_sum_type]
  rfl

end
end Twin.Mist
