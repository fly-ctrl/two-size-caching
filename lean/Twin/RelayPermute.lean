import Twin.RelaySame

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J}
    {p : I ≃ J} {s : Spec} {C Z : ℕ} {f : J → ℝ}
open Line

omit [Fintype I] [Fintype J] in
theorem box_eq (a : Match L U p) : L.box (f ∘ p) ↔ U.box f := by
  refine ⟨fun h j => ?_,fun h i => ?_⟩
  · obtain ⟨i,rfl⟩ := p.surjective j
    rw [a.size]
    exact h i
  rw [← a.size]
  exact h _

theorem lp_eq (a : Match L U p) : L.LP C (f ∘ p) ↔ U.LP C f := by
  unfold LP
  refine and_congr (box_eq a) (forall_congr' fun t => ?_)
  have g : U.cut f t=L.cut (f ∘ p) t := by
    unfold cut
    rw [← p.sum_comp]
    simp only [Function.comp_apply,active,unL,unR,a.slot]
    exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [g]

theorem forced_eq (a : Match L U p) :
    L.forcedLP C (f ∘ p) ↔ U.forcedLP C f := by
  have g (i : I) (b : Bool) : U.serveFrac f (p i,b)=L.serveFrac (f ∘ p) (i,b) := by
    classical
    unfold serveFrac
    rw [← p.sum_comp]
    simp only [Function.comp_apply,active,unL,unR,a.slot,a.size]
    exact sum_congr rfl fun _ _ => if_congr p.injective.eq_iff rfl (if_congr Iff.rfl rfl rfl)
  unfold forcedLP
  refine and_congr (box_eq a) ⟨?_,?_⟩
  · rintro h ⟨j,b⟩
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [g]
    exact h _
  rintro h ⟨i,b⟩
  rw [← g]
  exact h _

theorem value_eq (a : Match L U p) (s : Spec) (g : J → ℝ) :
    U.profit s g=L.profit s (g ∘ p) := by
  unfold profit
  rw [← p.sum_comp]
  simp only [Function.comp_apply,a.size]

theorem move_opt (a : Match L U p) {P : (I → ℝ) → Prop} {Q : (J → ℝ) → Prop}
    (g : ∀ y,P (y ∘ p) ↔ Q y) (h : L.opt s P Z (f ∘ p)) : U.opt s Q Z f := by
  refine ⟨⟨(g _).mp h.1.1,?_⟩,(value_eq a _ _).trans h.2.1,fun y b => ?_⟩
  · intro y z u v e
    have b := h.1.2 (y ∘ p) (z ∘ p) ((g _).mpr u) ((g _).mpr v) (fun i => e (p i))
    funext j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact congrFun b i
  rw [value_eq a]
  exact h.2.2 _ ((g _).mpr b)

end
end Twin.Relay
