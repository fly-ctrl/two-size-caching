import Twin.RelayVertex

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J}
    {p : I ≃ J} {s : Spec} {C Z : ℕ} {f : J → ℝ}
open Line

def feasible (w : L.Word s) (C Z : ℕ) :=
  ∃ p d,L.value s p+s.ca=Z ∧ ∀ b,w.input.Run b C (L.retain p) ∧
    w.input.Places b (L.retain p) C d

theorem push_locations (a : Match L U p) {w : L.Word s} (h : feasible w C Z) :
    feasible (a.word w) C Z := by
  obtain ⟨q,d,l,u⟩ := h
  let k := q ∘ p.symm
  have m := letters a w
  have eq (t : ℕ) (i : I) : U.retain k t (p i)=L.retain q t i := by
    simp only [retain,k,unL,unR,a.slot,Function.comp_apply,Equiv.symm_apply_apply]
    exact if_congr Iff.rfl rfl rfl
  refine ⟨k,d ∘ p.symm,?_,?_⟩
  · unfold Line.value
    rw [← p.sum_comp]
    simp only [k,Function.comp_apply,Equiv.symm_apply_apply,a.size]
    exact l
  intro b
  obtain ⟨y,r,_,g⟩ := m.lift_bill s (u b).1
  have e : y=U.retain k := by
    funext t j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact (g t i).trans (eq t i).symm
  subst y
  exact ⟨r,positions m (u b).2 eq⟩

end
end Twin.Relay
