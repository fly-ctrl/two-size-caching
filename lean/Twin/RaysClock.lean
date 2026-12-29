import Twin.RaysFull

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

structure Alike (s t : Spec) : Prop where
  a : s.a=t.a
  b : s.b=t.b
  ab : s.x≤s.y ↔ t.x≤t.y
  ba : s.y≤s.x ↔ t.y≤t.x

namespace Alike
variable (e : Alike s t)
include e
theorem basic : s.L=t.L := congrArg₂ Nat.lcm e.a e.b
theorem m : s.m=t.m := by rw [Spec.m,Spec.m,e.basic,e.a]
theorem h : s.h=t.h := by rw [Spec.h,Spec.h,e.basic,e.b]
end Alike

structure Clock (R : ℕ → ℕ → Prop) (u v x y : ℕ) : Prop where
  start : R u x
  stop : R v y
  ends : ∀ {i j},R i j → u≤i ∧ i≤v
  steps : ∀ {i j k l},R i j → R k l → (i≤k ↔ j≤l)

namespace Clock
theorem join (a : Clock R u v x y) (b : Clock S v w y z) :
    Clock (fun i j => R i j ∨ S i j) u w x z := by
  refine ⟨.inl a.start,.inr b.stop,?_,?_⟩
  · rintro i j (h|h)
    · have := b.ends b.stop
      have := a.ends h
      omega
    have := a.ends a.stop
    have := b.ends h
    omega
  rintro i j k l (g|g) (h|h)
  · exact a.steps g h
  · have := a.ends g
    have := b.ends h
    have := a.steps g a.stop
    have := b.steps b.start h
    omega
  · have := b.ends g
    have := a.ends h
    have := a.steps a.stop h
    have := a.steps h a.stop
    have := b.steps g b.start
    have := b.steps b.start g
    omega
  exact b.steps g h
end Clock

def matchJob (R : ℕ → ℕ → Prop) (i j : Job) :=
  R i.l j.l ∧ R i.r j.r ∧ i.i=j.i ∧ i.j=j.j ∧ i.d=j.d

structure Mirror (R : ℕ → ℕ → Prop) (A B : Capsule.Board) where
  eqv : A.N.Id ≃ B.N.Id
  tie : ∀ i,A.N.num.code i=B.N.num.code (eqv i)
  lead : ∀ i,A.lead i=B.lead (eqv i)
  job : ∀ i,matchJob R (A.N.job i) (B.N.job (eqv i))

end Axis

end

end Twin.Rays
