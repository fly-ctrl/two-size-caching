import Twin.RaysLayer

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

namespace Same
variable {I J : Type} [Fintype I] [Fintype J] {P : Line I} {Q : Line J}
    {C H D : ℕ} (e : Same P Q)

def symm : Same Q P := by
  refine ⟨e.f.symm,?_,?_⟩
  · intro i b
    simpa only [Equiv.apply_symm_apply] using (e.times (e.f.symm i) b).symm
  intro i
  simpa only [Equiv.apply_symm_apply] using (e.size (e.f.symm i)).symm

omit [Fintype I] [Fintype J] in
theorem active (i k) : P.active k i ↔ Q.active k (e.f i) := by
  rw [Line.active,leftEndpoint,rightEndpoint,e.times,e.times];rfl

omit [Fintype I] [Fintype J] in
theorem physical {p : J → Bool} {d : J → ℕ} (a : Physical Q p C d) :
    Physical P (p ∘ e.f) C (d ∘ e.f) := by
  have h (i b j) (x : atEvent P (p ∘ e.f) (i,b) j) : atEvent Q p (e.f i,b) (e.f j) := by
    simp only [atEvent,e.times,e.active,e.f.injective.eq_iff,Function.comp_apply] at x ⊢
    exact x
  constructor
  · intro i;rw [e.size];exact a.cell _
  rintro ⟨i,b⟩ j k n u v
  rw [e.size,e.size]
  exact a.free _ _ _ (e.f.injective.ne n) (h _ _ _ u) (h _ _ _ v)

theorem value (p : J → Bool) : P.value s (p ∘ e.f)=Q.value s p := by
  rw [Line.value,Line.value,← Equiv.sum_comp e.f]
  simp only [Function.comp_apply,e.size]

include e in
theorem planBack {s : Spec} (h : plan Q s C H D) : plan P s C H D := by
  obtain ⟨p,d,a,k⟩ := h
  exact ⟨_,_,e.physical a,(congrArg (· + D) (e.value p)).trans k⟩

end Same

end Axis

end

end Twin.Rays
