import Twin.RaysBands

namespace Twin.Rays
open Finset Capsule Row

namespace Turn
open Capsule.Mix
variable {n t C D : ℕ} {s : Spec} {M : Finset (Fin n)} {p : (net s M t).Pick}

theorem middle (q : Charge s (net s M t) p C t (Mix.finish s t) D) (r) :
    pre (w s M t p) r ≤ pre (z s M t p) r + δ s M t p +
      (C-head s M t p)+(if s.x=s.y then 0 else C-center s M t p) := by
  have := s.hx
  have := s.hy
  have a : t<t+s.x := by omega
  have b : t+s.x<Mix.finish s t := by unfold Mix.finish;omega
  have f := q.account _ a b r
  rw [starts_mid _ _ _ _ a, stops_mid _ _ _ _ b,if_pos rfl,gaps _ _ _ _ _ a b (.inl rfl)] at f
  by_cases e : s.x=s.y
  · rw [part_same _ _ _ _ _ e,part_same _ _ _ _ _ e,if_pos (by omega)] at f
    rw [if_pos e]
    omega
  have m : t<t+s.y := by omega
  have n : t+s.y<Mix.finish s t := by unfold Mix.finish;omega
  have g := q.account _ m n r
  rw [starts_mid _ _ _ _ m, stops_mid _ _ _ _ n,if_neg (by omega),
      gaps _ _ _ _ _ m n (.inr rfl)] at g
  rw [← part_join s M t _ r e,← part_join s M t _ r e,if_neg e]
  rcases lt_or_gt_of_ne e with l|l
  · rw [if_pos (by omega)] at f
    rw [if_neg (by omega)] at g
    omega
  rw [if_neg (by omega)] at f
  rw [if_pos (by omega)] at g
  omega

theorem loose {V U : Row n} {d}
    (co : Nat.Coprime s.a s.b) (a : s.L∣C)
    (q : Walk (block s M) C V U 0 d D) (e : D<limit s) :
    (D=0 ∨ bottom s≤D) ∧ ∀ r,pre U r+d<pre V r+s.L := by
  obtain ⟨t,p,h,l,b,f⟩ := q
  have u : Charge s (net s M t) p C t (Mix.finish s t) D := by
    unfold Mix.finish
    rw [add_assoc]
    exact h
  obtain ⟨g,k⟩ := bands co a u e
  refine ⟨g,fun r => ?_⟩
  have w := middle u r
  have i := delta_le s M t p
  have j : (net s M t).starts p t r≤pre V r+0 := l r
  rw [starts_in s M t p r] at j
  have o : (net s M t).stops p (Mix.finish s t) r=pre U r := by
    unfold Mix.finish;rw [add_assoc];exact b r
  rw [stops_out s M t p r] at o
  have m : d=C-tail s M t p := by
    unfold tail Mix.finish;rw [add_assoc];exact f
  unfold drop at k
  omega

end Turn

end Twin.Rays
