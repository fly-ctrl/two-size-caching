import Twin.PolyCodes

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {n k : ℕ}
noncomputable def conflict (P : Fin n → Fin n → Prop) : Graph n := by
  classical
  exact fun i j => decide (¬P i j)

theorem conflict_iff (P : Fin n → Fin n → Prop) (i j : Fin n) :
    conflict P i j=true ↔ ¬P i j := by
  classical
  exact decide_eq_true_iff

theorem independent_set {P : Fin n → Fin n → Prop}
    (sym : ∀ i j, P i j → P j i) (S : Finset (Fin n)) :
    (conflict P).Free S ↔ ∀ i ∈ S, ∀ j ∈ S, i≠j → P i j := by
  constructor
  · intro a i hi j hj d
    rcases lt_or_gt_of_ne d with l|l
    · exact by_contra fun g => a i j l ((conflict_iff _ _ _).mpr g) hi hj
    · apply sym
      exact by_contra fun g => a j i l ((conflict_iff _ _ _).mpr g) hj hi
  intro a i j lt g hi hj
  exact (conflict_iff _ _ _).mp g (a i hi j hj lt.ne)

theorem representative {P : Fin n → Fin n → Prop}
    (sym : ∀ i j, P i j → P j i) (f : Fin n → Fin k)
    (neq : ∀ i j, P i j → f i ≠ f j) :
    (conflict P).Independent k ↔
      ∃ p : Fin k → Fin n, (∀ t, f (p t)=t) ∧ ∀ t u, t≠u → P (p t) (p u) := by
  constructor
  · rintro ⟨S,s,b⟩
    have a := (independent_set sym S).mp b
    let c : ↥S → Fin k := fun i => f i.val
    have n : Function.Injective c := by
      intro i j g
      exact Subtype.ext (by_contra fun w => neq _ _ (a _ i.property _ j.property w) g)
    have q := (Fintype.bijective_iff_injective_and_card c).mpr
      ⟨n,by simp [s]⟩
    choose p e using q.2
    refine ⟨fun t => (p t).val,e,?_⟩
    intro t u d
    exact a _ (p t).property _ (p u).property fun g =>
      d ((e t).symm.trans ((congrArg f g).trans (e u)))
  rintro ⟨p,a,h⟩
  have inj : Function.Injective p := Function.LeftInverse.injective a
  refine ⟨univ.image p,by simp [card_image_of_injective _ inj],(independent_set sym _).mpr ?_⟩
  intro i b j c d
  obtain ⟨t,_,rfl⟩ := mem_image.mp b
  obtain ⟨u,_,rfl⟩ := mem_image.mp c
  exact h t u (fun e => d (congrArg p e))

end
end Twin.Poly
