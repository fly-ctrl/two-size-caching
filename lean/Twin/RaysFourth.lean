import Twin.RaysReserve

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Mix
variable {V W : Row n} {M : Finset (Fin n)} {i j : Fin n}
    (z : Switch s M V W i j) (t : ℕ)

variable (h : Half s V M i j) (c : banded s C V)

def home (s : Spec) (M : Finset (Fin n)) (V W : Row n) (j : Fin n) (t) :
    (net s M t).Id → ℕ :=
  Sum.elim (Sum.elim (reserve s M V j t) (Copy.location (Mix.last s M t) W W))
    (fun _ => s.L)

include h in
theorem window2 : window V j s.L s.a := by
  have u := pre_step V i
  rw [h.a,h.va,pre_zero,zero_add] at u
  rw [window,pre_step,h.vb,h.b,u]
  have := s.a_le
  omega

include h z in
theorem window1 : window W i s.L s.a := by
  rw [window,pre_step,h.a,z.wa,pre_zero]
  have := s.a_le
  omega

include z h c in
theorem homes (d : banded s C W) :
    Stored (Mix.board s M t) C (Switch.play s M V W (hole s j) t)
      (home s M V W j t) := by
  have l := last_supply d M t
  have g := l.seated (V:=W) (fun _ => le_rfl) d (size_last _ _ _)
  have w := window2 h
  have a : Stored ⟨Mix.back s n t,fun _ => true⟩ C (fun _ => true) (fun _ => s.L) := by
    refine ⟨fun _ => ⟨Nat.dvd_lcm_left _ _,w.2.trans ((pre_le _ _).trans_eq c.1)⟩,?_,?_⟩
    · intro x y m;exact (m (Subsingleton.elim (α:=Unit) x y)).elim
    intro _ e;contradiction
  refine ((occupied t h c).add g ?_).add a ?_
  · intro u v _ _
    rcases z.clear (reserved t h c u) (l.window (V:=W) (fun _ => le_rfl) v) with y|y|⟨l,r⟩
    · exact .inl y
    · right;left
      exact .inr ⟨congrArg (mid s M t) y,le_of_eq (congrArg (fun v : Fin n => v.val+1) y)⟩
    exact .inr (.inl (.inl (show mid s M t u.1 < mid s M t v.1 by rw [l,r];exact z.early t)))
  rintro (u|u) _ _ _
  · by_cases y : u.1=j
    · left;right
      have p := ((supply t h c).range V u).1
      have r := pre_step V i
      rw [h.a,h.va,pre_zero,zero_add] at r
      change s.L+s.a ≤ reserve s M V j t u
      unfold reserve
      rw [y,hole,if_pos rfl]
      rw [y,h.b,r] at p
      have := s.hab
      omega
    exact .inl ((reserved t h c u).apart w y)
  by_cases y : u.1=i
  · right;right
    exact .inr ⟨show t+s.x=mid s M t u.1 by simp [y,mid,h.early],Nat.zero_le _⟩
  exact .inl ((l.window (V:=W) (fun _ => le_rfl) u).apart (window1 z h) y)

end Border

end

end Twin.Rays
