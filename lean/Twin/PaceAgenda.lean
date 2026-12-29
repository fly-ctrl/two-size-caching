import Twin.PaceIndex

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Series Reduction Sequence
variable {n k r : D → ℕ} {F : ∀ x, ℕ → Graph (n x)}

structure Periods (R : D → Env) {n : D → ℕ} (F : ∀ x, ℕ → Graph (n x)) : Prop where
  size : Easy R n
  graphs : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t : T → ℕ⦄, Easy V t → Matrix V (n:=fun x => n (p x)) (fun x => F (p x) (t x))

namespace Periods
variable (s : Spec) (c : Periods R F) (a : Easy R k) (b : Easy R r)
include c a b

theorem lengths {l : D → ℕ} (e : Easy R l) :
    Easy R (fun x => lens s (F x) (k x) (l x) (r x)) := by
  apply b.collect
  intro T V p h i u
  exact (c.graphs h ((h e).add u)).trials s (h a)

omit a b in
theorem pull {p : D' → D} (h : View R S p) :
    Periods S (n:=fun x => n (p x)) (fun x => F (p x)) :=
  ⟨h c.size,fun {_ _ _} v {_} e => c.graphs (h.thenView v) e⟩

theorem script :
    Script R (n:=n) (fun x => blocks s (F x) (k x) 0 (r x)) := by
  refine ⟨(c.lengths s a b (num _ 0)).congr (fun _ => (length_blocks _ _ _ _ _).symm),?_⟩
  intro T V p h i y T' V' q u w z
  simp only [locate]
  have h' := h.thenView u
  apply (h' b).any
  intro J E v f l g
  have d := h'.thenView f
  have e := c.graphs d ((num E 0).add g)
  have plan := e.script s (d a)
  have x := (c.pull d).lengths s (d a) g (num _ 0)
  apply plan.len.any
  intro J' E' v' f' j g'
  exact (((f.thenView f') (u y)).eq ((f' x).add g')).and
    (plan.get f' j g' (View.id E') _ ((f.thenView f') z))

theorem read : Reads R (fun x => network s (F x) (k x) (r x)) :=
  (c.script s a b).build s c.size (num _ 0)

theorem target : Easy R (fun x => score s (F x) (k x) (r x)) :=
  a.mul ((num _ (s.h*s.cb)).add
    ((c.script s a b).len.mul (num _ (s.m*s.ca+2*s.h*s.cb))))

end Periods

end
end Twin.Pace

