import Twin.RaysClock

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

namespace Mirror
variable {A B C D : Capsule.Board}

def grow (h : Mirror R A B) (k : ∀ i j,R i j → S i j) : Mirror S A B :=
  ⟨h.eqv,h.tie,h.lead,fun i => ⟨k _ _ (h.job i).1,k _ _ (h.job i).2.1,(h.job i).2.2⟩⟩

def plus (h : Mirror R A B) (k : Mirror R C D) : Mirror R (A.plus C) (B.plus D) := by
  refine ⟨Equiv.sumCongr h.eqv k.eqv,?_,?_,?_⟩
  · rintro (i|i)
    · exact h.tie i
    exact congrArg₂ Nat.add (Fintype.card_congr h.eqv) (k.tie i)
  · rintro (i|i)
    · exact h.lead i
    exact k.lead i
  rintro (i|i)
  · exact h.job i
  exact k.job i

def group {F G : Bundle n} (e : F.num=G.num)
    (h : ∀ i,matchJob R (F.task i) (G.task i)) :
    Mirror R (Copy.group F) (Copy.group G) := by
  cases F with
  | mk p f =>
    cases G with
    | mk q g =>
      change p=q at e
      subst q
      exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun i => h i.1⟩
end Mirror

def aligned (A : Block s n) (B : Block t n) :=
  ∀ u x,∃ R,Clock R u (u+A.duration) x (x+B.duration) ∧
     Nonempty (Mirror R (A.out u) (B.out x))

theorem aligned.seq {A C : Block s n} {B D : Block t n}
    (h : aligned A B) (k : aligned C D) : aligned (A.seq C) (B.seq D) := by
  intro u x
  obtain ⟨R,a,⟨b⟩⟩ := h u x
  obtain ⟨S,c,⟨d⟩⟩ := k (u+A.duration) (x+B.duration)
  refine ⟨fun i j => R i j ∨ S i j,?_,⟨?_⟩⟩
  · simp only [Block.seq,← add_assoc]
    exact a.join c
  exact (b.grow (S:=fun i j => R i j ∨ S i j) (fun _ _ => Or.inl)).plus
    (d.grow (fun _ _ => Or.inr))

end Axis

end

end Twin.Rays
