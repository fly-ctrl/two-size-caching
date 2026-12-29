import Twin.RaysFront

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

theorem leave_small (i : Fin (2*s.m)) :
    G.cut≤G.path.r (.inl i) ↔ G.i≤i.val := by
  have := G.last
  simp only [rightEndpoint,path,release,Sum.elim_inl,cut,num,↓reduceIte]
  split <;> omega

theorem leave_large (i : Fin (big s v)) :
    G.cut≤G.path.r (.inr i) ↔ G.j≤i.val := by
  simp only [rightEndpoint,path,release,Sum.elim_inr,cut,num,↓reduceIte]
  split <;> omega

theorem unique1 {x y : Ix s v} (h : G.path.l x=G.path.l y) : x=y := by
  cases x <;> cases y <;>
    simp only [leftEndpoint,path,enter,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,↓reduceIte,
      Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at * <;> omega

theorem unique2 {x y : Ix s v} (h : G.path.r x=G.path.r y) : x=y := by
  have := G.ib
  have := G.last
  cases x <;> cases y <;>
    simp only [rightEndpoint,path,release,cut,num,Sum.elim_inl,Sum.elim_inr,↓reduceIte,
      Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at * <;> split_ifs at h <;> omega

theorem word : G.path.Word s := by
  refine ⟨fun i => (G.openAll i).trans_le (G.closes i).1,?_,?_,?_⟩
  · rintro ⟨i,_|_⟩
    · exact (G.openAll i).trans ((G.closes i).1.trans_lt (G.closes i).2)
    exact (G.closes i).2
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
    · exact congrArg (fun u => (u,false)) (G.unique1 h)
    · exact ((G.openAll i).not_ge ((G.closes j).1.trans_eq h.symm)).elim
    · exact ((G.openAll j).not_ge ((G.closes i).1.trans_eq h)).elim
    exact congrArg (fun u => (u,true)) (G.unique2 h)
  rintro (i|j)
  · exact Or.inl rfl
  exact Or.inr rfl

theorem joint {w : ℕ} (F : Formula w) : Joint s G.path (body s F).path G.cut (Seam.split s F) := by
  refine ⟨G.word,(body s F).valid,G.bound,?_,G.opens,Seam.later⟩
  unfold Seam.split Pier.Views.cut
  exact (card_filter_le _ _).trans (by simp [Line.length])

end Start.Setup

end

end Twin.Rays
