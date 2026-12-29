import Twin.RaysPin

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d in
theorem witnesses :
    witness L s r C U V s.a (if r then 1 else 0) ∧
    witness L s r C U V s.b (if r then 0 else 1) ∧
    witness L s r C U V 0 (minimum s r) ∧
    (P → witness L s r C U V 0 0) := by
  have h : Alike s (probe s r) := pay_side d (by omega) _
  have g := reg (probe s r) h
  obtain ⟨x,y,z⟩ := g.available
  have c : change (probe s r)=minimum s r*(s.b+2+1) :=
    (raised s r _ (by omega)).2
  have := s.hab
  refine ⟨pin reg d (by split <;> omega) ?_,pin reg d (by split <;> omega) ?_,
    pin reg d (by cases r <;> simp [minimum,low];omega) ?_,fun p => pin reg d (by omega) ?_⟩
  · have a : (s.b+2)*s.a+(s.b+2+1)*(if r then 1 else 0)=(probe s r).ca := by
      cases r <;> simp [probe,mul_comm]
    rw [a];exact x
  · have a : (s.b+2)*s.b+(s.b+2+1)*(if r then 0 else 1)=(probe s r).cb := by
      cases r <;> simp [probe,mul_comm]
    rw [a];exact y
  · rw [mul_zero,zero_add,mul_comm,← c]
    exact z (sale h d).ne
  rw [mul_zero,mul_zero,add_zero]
  exact g.yes p

end Axis

end

end Twin.Rays
