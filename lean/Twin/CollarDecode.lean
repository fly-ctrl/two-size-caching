import Twin.CollarInside

namespace Twin.Collar
open Finset Direct

open Direct.Layout
variable {n : ℕ} {G : Graph n} {s : Spec} {k C : ℕ}
  {p : Obj (Id G k) → Bool} {d : Obj (Id G k) → ℕ}
  (f : Valid (wrap s (trace G k).line) p d C)

include f
theorem none_marked (w : C/s.a=k+2) (j : Big (Id G k)) (h : outside p j=true) :
    marked G k (inside p)=∅ := by
  have l := measured w f
  obtain ⟨r,m⟩ := avoids f w (trace G k).page h
  apply eq_empty_of_forall_notMem
  intro i e
  have z : (panel G k i).full (inside p) := (mem_filter.mp e).2
  obtain ⟨a,u⟩ := ((panel G k i).perm l z).surjective r
  exact m _ u

theorem release (w : C/s.a=k+2) {t} (h : C*s.cb<t)
    (e : (n*(k+1)+t)*s.ca≤(wrap s (trace G k).line).value s p) :
    yieldOf (outside p)=0 := by
  have g := large_gain f _ _ h e
  have y := Direct.Layout.bound (measured w f)
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j z
  rw [none_marked f w j (mem_filter.mp z).2,card_empty] at y
  omega

theorem decode (w : C/s.a=k+2) {t} (h : C*s.cb<t)
    (e : (n*(k+1)+t)*s.ca≤(wrap s (trace G k).line).value s p) :
    G.Independent t := by
  have y := release f w h e
  rw [earned,y,zero_mul,add_zero] at e
  exact (selection G k t).mp ⟨_,_,measured w f,(Nat.le_of_mul_le_mul_right e s.hca)⟩

end Twin.Collar
