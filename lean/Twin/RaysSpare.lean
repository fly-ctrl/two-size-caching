import Twin.RaysApart

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

variable {c : Bool}

theorem height_spare (s : Spec) (v) : spare s v+s.L=capacity s v := by
  have u := sizeD (s:=s) (v:=v)
  unfold spare
  omega

theorem whole_cell (i) :
    G.path.size i∣G.place c i ∧ G.place c i+G.path.size i≤capacity s v := by
  have k := height_spare s v
  have l : s.L∣spare s v := by
    rw [← Nat.add_sub_cancel (spare s v) s.L,k]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl _)
  rw [place]
  split
  next y =>
    rcases G.word.sizes i with a|a
    · rw [a]
      exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) l,by have := s.a_le;omega⟩
    rw [a]
    exact ⟨dvd_trans (Nat.dvd_lcm_right _ _) l,by have := s.b_le;omega⟩
  next x =>
    have a : s.a∣2*s.L := dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _
    have b : s.b∣2*s.L := dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) _
    rcases i with i|j
    · have q := G.free_spare x trivial
      refine ⟨?_,q.trans (by omega)⟩
      change s.a∣G.busy c (.inl i)
      simp only [busy,Sum.elim_inl]
      split
      · exact dvd_mul_right ..
      exact dvd_add a (dvd_mul_right ..)
    by_cases h : j.val<G.j
    · have q := G.free_spare x (h.trans G.mid)
      refine ⟨?_,q.trans (by omega)⟩
      change s.b∣G.busy c (.inr j)
      simp only [busy,Sum.elim_inr,if_pos h]
      exact dvd_add (Nat.dvd_sub b (dvd_mul_right ..)) (dvd_mul_right ..)
    have m : G.busy c (.inr j)=home s v (.inr j) := by simp [busy,home,h]
    rw [m]
    exact G.cells _

theorem ends_last (d : Fin (big s v)) (w : base s v≤d.val) :
    G.path.l (G.skip c)<G.path.l (.inr d) ∧ G.path.r (.inr d)<G.path.r (G.skip c) := by
  have := G.ib
  have := G.last
  have := G.mid
  have := G.jb
  cases c <;> simp only [leftEndpoint,rightEndpoint,path,enter,release,cut,num,skip,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

theorem shorter {j e} (u : atEvent G.path (G.take c) e (G.skip c))
    (k : atEvent G.path (G.take c) e j) (x : j≠G.skip c) :
    Apart (G.place c j) (G.path.size j) (G.place c (G.skip c)) (G.path.size (G.skip c)) := by
  have l : G.skip c=e.1 := u.resolve_right (by simp [take])
  refine .inl ?_
  rw [place,if_neg x,place,if_pos rfl]
  apply G.free_spare x
  rcases j with j|j
  · exact trivial
  change j.val < base s v
  by_contra! p
  have m := G.ends_last (c:=c) j p
  have z := between G.word k
  unfold Line.covers at z
  rcases e with ⟨e,_|_⟩ <;> change G.skip c=e at l <;> subst e
  · exact m.1.not_ge z.1
  exact m.2.not_ge z.2

end Start.Setup

end

end Twin.Rays
