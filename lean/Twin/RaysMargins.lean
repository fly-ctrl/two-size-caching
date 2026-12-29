import Twin.RaysTransport

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

namespace Same
variable {I J : Type} [Fintype I] [Fintype J] {P : Line I} {Q : Line J}
    {C H D : ℕ} (e : Same P Q)

theorem lp {g : J → ℝ} (a : Q.LP C g) : P.LP C (g ∘ e.f) := by
  constructor
  · intro i
    rw [e.size]
    exact a.1 _
  intro u
  refine le_trans (le_of_eq ?_) (a.2 u)
  rw [Line.cut,Line.cut,← Equiv.sum_comp e.f]
  apply sum_congr rfl
  intro i _
  exact if_congr (e.active _ _) rfl rfl

theorem profit (g : J → ℝ) : P.profit s (g ∘ e.f)=Q.profit s g := by
  rw [Line.profit,Line.profit,← Equiv.sum_comp e.f]
  simp only [Function.comp_apply,e.size]

theorem fits (p : I → Bool) (a : P.Fits p C) : Q.Fits (p ∘ e.f.symm) C := by
  have h := e.symm.lp ((P.binary p).mpr a)
  rw [show P.units p ∘ e.symm.f=Q.units (p ∘ e.f.symm) by
    funext i
    simp only [Line.units,Function.comp_apply,e.symm.size]
    rfl] at h
  exact (Q.binary _).mp h

include e in
theorem upper (h : ∀ g,Q.LP C g → Q.profit s g ≤ H) (p) (a : P.LP C p) :
    P.profit s p ≤ H := by
  rw [← e.symm.profit p]
  exact h _ (e.symm.lp a)

include e in
theorem reject {W : Prop}
    (h : ∀ q,Q.Fits q C → Q.value s q+D≤H ∨ W)
    (p) (a : P.Fits p C) : P.value s p+D≤H ∨ W := by
  rw [← e.symm.value p]
  exact h _ (e.fits p a)

end Same

end Axis

end

end Twin.Rays
