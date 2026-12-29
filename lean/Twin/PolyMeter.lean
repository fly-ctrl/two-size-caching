import Twin.PolyBudget

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Term
open Twin.Poly.Bound

theorem cost_le (t : Term) (e : Env) (m : ℕ) (h : e.small m) :
    t.cost e ≤ t.estimate.eval m := by
  induction t generalizing e m with
  | lit k => simp [cost,estimate,eval,val]
  | var i => simp only [cost,estimate,add_eq,eval,val,add_zero]; exact Nat.add_le_add_left (h i).2 _
  | read a ih =>
    simp only [cost,val,estimate,add_eq,eval]
    exact Nat.add_le_add (Nat.add_le_add_left (h _).1 _) (ih _ _ h)
  | bin p a b ih ig =>
    have da := ih _ _ h
    have db := ig _ _ h
    have x := (le_cost a e).trans da
    have y := (le_cost b e).trans db
    simp only [cost,val,estimate,add_eq,eval]
    exact Nat.add_le_add (Nat.add_le_add_left ((p.limit _ _).trans
      (Nat.add_le_add (Nat.add_le_add x y) (Nat.mul_le_mul x y))) _) (Nat.add_le_add da db)
  | cond c a b ic ih ig =>
    have da := ih _ _ h
    have db := ig _ _ h
    have x := (le_cost a e).trans da
    have y := (le_cost b e).trans db
    have d := ic _ _ h
    simp only [cost,val,estimate,add_eq,eval]
    split <;> omega
  | loop n b ih ig =>
    have d := ih _ _ h
    have x := (le_cost n e).trans d
    let l := m+n.estimate.eval m
    have s : ∑ i : Fin (n.val e), b.cost (e.push i.val) ≤ n.estimate.eval m*b.estimate.eval l := by
      refine le_trans (b:=∑ _i : Fin (n.val e), b.estimate.eval l) ?_ ?_
      · apply sum_le_sum
        intro i _
        exact ig _ _ ((h.mono (Nat.le_add_right m _)).push (by
          exact i.isLt.le.trans (x.trans (Nat.le_add_left _ _))))
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ x
    have v := sum_le_sum (s:=univ) (fun i (_ : i∈(@univ (Fin (n.val e)) _)) =>
      le_cost b (e.push i.val))
    simp only [cost,val,estimate,add_eq,compose,eval]
    unfold l at s
    omega

theorem polynomial (t : Term) : ∃ d : ℕ, ∀ m (e : Env), e.small m →
    t.val e≤t.cost e ∧ t.cost e≤(m+2)^d := by
  obtain ⟨d,k⟩ := t.estimate.power
  exact ⟨d,fun m e h => ⟨t.le_cost e,(t.cost_le _ _ h).trans (k m)⟩⟩
end Term

end
end Twin.Poly
