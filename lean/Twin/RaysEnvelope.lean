import Twin.RaysMargins

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop}

def aim (t : Spec) (U V : ℕ) := U*t.ca+V*t.cb

structure Frontier (P : Prop) (s : Spec) (L : Line I) (C U V : ℕ) : Prop where
  word : L.Word s
  bound : ∀ g,L.LP C g → L.profit s g ≤ aim s U V
  reject : ∀ p,L.Fits p C → L.value s p+gap s≤aim s U V ∨ P
  yes : P → plan L s C (aim s U V) 0
  available : plan L s C (aim s U V) s.ca ∧ plan L s C (aim s U V) s.cb ∧
    (s.x≠s.y → plan L s C (aim s U V) (change s))

def Region (P : Prop) (s : Spec) (L : Line I) (C U V : ℕ) :=
  ∀ t,Alike s t → Frontier P t L C U V

theorem Alike.self (s : Spec) : Alike s s := ⟨rfl,rfl,.rfl,.rfl⟩

open Capsule.CNF

theorem region (G : Source v) (A : Start.Setup s (2*mass G)) (co : Nat.Coprime s.a s.b) :
    Region (∃ x,sat G x) s (Make.path G A) (Make.cap G s) (Make.U G s) (Make.V G s) := by
  intro t e
  let B := e.front A
  have c : Nat.Coprime t.a t.b := e.a ▸ e.b ▸ co
  have a := Make.result G B c
  obtain ⟨k⟩ := e.word A (Make.formula G)
  have f : Same (Make.path G A) (Make.path G B) := k
  have u : Make.U G s=Make.U G t := by simp only [Make.U,Make.small,e.h,e.m,e.a]
  have w : Make.V G s=Make.V G t := by simp only [Make.V,Make.large,e.h,e.a]
  have d : Make.cap G s=Make.cap G t := by rw [Make.cap,Make.cap,capacity,capacity,e.basic]
  rw [d,u,w]
  refine ⟨?_,?_ ,?_,?_,?_⟩
  · have b := A.proper (Make.formula G)
    refine ⟨b.order,b.bound,b.unique,fun i => ?_⟩
    rw [f.size]
    exact a.proper.sizes _
  · unfold aim
    rw [← Make.bill G B]
    exact f.upper a.opt.2.2
  · unfold aim
    rw [← Make.bill G B]
    exact f.reject a.reject
  · unfold aim
    rw [← Make.bill G B]
    exact fun h => f.planBack (a.success h)
  unfold aim
  rw [← Make.bill G B]
  obtain ⟨l,p,z⟩ := Make.nearby G B c
  exact ⟨f.planBack l,f.planBack p,fun h => f.planBack (z h)⟩

end Axis

end

end Twin.Rays
