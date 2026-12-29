import Twin.RaysLift

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Swap
variable {s : Spec} {v : ℕ} {x y : Bits v} {i : Fin v} {p : Fin 3} {σ : Bool}
    {e : Triple v} {U : Panel v}

variable {A : Block s (Cols v)}

def Reach (s : Spec) (x : Bits v) (A : Block s (Cols v)) :=
  ∀ (w : Bits v), (∀ j,x j=true → w j=true) → ∀ p,
     Carry A (capacity s v) (grid s w p) (stop s v) (change s)

theorem beginAt (q : polarity s σ) (co : Nat.Coprime s.a s.b)
    (r : Flip x y (e 0)) (b : σ=true → e 1=e 0) (u : continuation s y A 0) :
    Reach s x ((clause s σ e).seq A) := by
  intro w g p
  have a := r.clause co q b (Capsule.shift s g (p:=p) (.inl rfl))
  exact a.seq (free (u y (fun _ => id) _))

theorem prev (k : Reach s x A) (es : List (Triple v)) (u : ∀ e∈es,hit false x e) :
    Reach s x (line s false es A) := by
  induction es with
  | nil => exact k
  | cons e es ih =>
    intro w g p
    obtain ⟨j,b⟩ := u e (.head _)
    have z := clause_plan (Capsule.shift s g (p:=p) (q:=j) (.inl rfl)) false e
    rw [if_pos b] at z
    have m := (free z).seq (ih (fun i a => u i (.tail _ a)) x (fun _ => id) j)
    rw [zero_add] at m
    exact m

theorem Flip.lower (g : Flip x y i) (j) (e : x j=true) : y j=true := by
  by_cases h : j=i
  · exact h.symm ▸ g.high
  exact (g.keep j h).symm.trans e

theorem Flip.down (g : Flip x y i) (a : hit false y e) : hit false x e := by
  obtain ⟨k,b⟩ := a
  refine ⟨k,Bool.eq_false_iff.mpr (fun h => ?_)⟩
  exact Bool.false_ne_true (b.symm.trans (g.lower _ h))

end Swap

end

end Twin.Rays
