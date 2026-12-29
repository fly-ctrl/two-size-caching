import Twin.PolyCReal

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {f g u : Fun}

theorem Impl.adjust (a : Impl f) (b : Impl g) (l : Bool) :
    Impl (fun x y => Counter.adjust l (f x y) (g x y)) := by
  intro k r h
  obtain ⟨c,p,z⟩ := a k r h
  obtain ⟨d,q,v⟩ := b (k+1) r (h.mono (Nat.le_succ _))
  refine ⟨.seq c (.seq d (transfer l k (k+1))),p+q * .fixed 5 + .fixed 3,?_⟩
  intro x s m e w
  obtain ⟨u,i⟩ := z x s m e w
  have y := h.fetch s (f x (fetch r s)) le_rfl
  have t := v x _ m (e.high (f x (fetch r s))) (by rw [y]; exact w)
  rw [y] at t
  obtain ⟨j,t⟩ := t
  dsimp only [Bound.add_eq,Bound.mul_eq,Bound.eval]
  constructor
  · cases l <;> simp only [Counter.adjust,Bool.false_eq_true,↓reduceIte] <;> omega
  exact (i.seq (t.seq (combine x l (e (k+1) (by omega)) _ _))).mono (by omega)

theorem Impl.add (a : Impl f) (b : Impl g) : Impl (fun x y => f x y+g x y) :=
  a.adjust b true
theorem Impl.sub (a : Impl f) (b : Impl g) : Impl (fun x y => f x y-g x y) :=
  a.adjust b false

theorem Impl.cond (a : Impl f) (b : Impl g) (c : Impl u) :
    Impl (fun x y => if f x y=0 then g x y else u x y) := by
  intro k r h
  obtain ⟨d,p,z⟩ := a k r h
  obtain ⟨l,q,v⟩ := b k r h
  obtain ⟨j,o,y⟩ := c k r h
  refine ⟨.seq d (.branch (.pos k) (.seq (clear k) j) l),
    p * .fixed 3+q+o+ .fixed 4,?_⟩
  intro x s m e w
  obtain ⟨n,run⟩ := z x s m e w
  have α := e k le_rfl
  dsimp only [Bound.add_eq,Bound.mul_eq,Bound.eval]
  split
  · next t =>
      obtain ⟨g',β⟩ := v x s m e w
      rw [t,Store.same α] at run
      refine ⟨by omega,(run.seq (Exec.no ?_ β)).mono (by omega)⟩
      simp [Test.eval,α]
  next t =>
    obtain ⟨g',β⟩ := y x s m e w
    have γ := (restore x α (f x (fetch r s))).seq β
    refine ⟨by omega,(run.seq (Exec.yes ?_ γ)).mono (by omega)⟩
    simp [Test.eval,Nat.pos_of_ne_zero t]

end Counter

end
end Twin.Poly

