import Twin.RaysSpare

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

theorem usable (c : Bool) :
    Low G.path (G.take c) (capacity s v) G.cut (2*s.L) := by
  refine ⟨G.place c,⟨fun i => G.whole_cell i,?_⟩,?_⟩
  · intro e i j ne x y
    by_cases h : i=G.skip c
    · subst i; exact (G.shorter x y (Ne.symm ne)).symm
    by_cases g : j=G.skip c
    · subst j; exact G.shorter y x ne
    exact G.separate h g ne
  intro i r
  unfold place
  split
  · exact Nat.le_add_right _ _
  rcases i with i|j
  · simp only [busy,Sum.elim_inl,if_neg (G.leave_small i |>.mp r).not_gt]
    exact Nat.le_add_right _ _
  simp only [busy,Sum.elim_inr,if_neg (G.leave_large j |>.mp r).not_gt]
  exact Nat.le_add_right _ _

theorem cost (c : Bool) : G.path.value s (G.take c) + (if c then s.ca else s.cb) =
    G.path.value s (fun _ => true) := by
  have m : (if c then s.ca else s.cb) =
      ∑ j,if j=G.skip c then s.fee (G.path.size j) else 0 := by
    rw [Finset.sum_ite_eq' _ (G.skip c)]
    cases c <;> simp [skip,path]
  rw [Line.value,Line.value,m,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i=G.skip c
  · simp [take,h]
  simp [take,h,Ne.symm h]

theorem paste (F : Formula v) (x)
    (p : (repeatAll s F).sat x) (q d k)
    (l : pre (table s x) 1≤d) (m : Low G.path q (capacity s v) G.cut d)
    (z : G.path.value s q+k=G.path.value s (fun _ => true)) :
    plan (G.file F) s (capacity s v) (G.height F) k := by
  obtain ⟨u,h,e⟩ := m
  obtain ⟨t,y,w,b⟩ := housed s p
  have r := from_house ((body s _).good 0) w.toStored
  have f := (G.joint _).physical h r d e (fun i j => (small_home w i j).trans l)
  refine ⟨_,_,f,?_⟩
  rw [file,wire,value_add,height,optimum]
  change G.path.value s q+(body s (repeatAll s F)).path.value s t + _=_
  omega

theorem yes (F : Formula v) (a : begins (repeatAll s F)) (w : signedOff (repeatAll s F)) :
    plan (G.file F) s (capacity s v) (G.height F) 0 := by
  obtain ⟨x,m,f⟩ := w
  exact G.paste F x m _ _ _ (((first_limit s x a).2 f).le.trans
    (Nat.le_add_right _ _)) G.red rfl

theorem alternatives (F : Formula v) (a : begins (repeatAll s F))
    (w : ∃ x,(repeatAll s F).sat x) (c : Bool) :
    plan (G.file F) s (capacity s v) (G.height F) (if c then s.ca else s.cb) := by
  obtain ⟨x,m⟩ := w
  exact G.paste F x m _ _ _ (first_limit s x a).1 (G.usable c) (G.cost c)

end Start.Setup

end

end Twin.Rays
