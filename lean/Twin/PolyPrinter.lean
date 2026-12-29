import Twin.PolyTriple

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Reduction

variable (s : Spec) {n k : D → ℕ} {G : ∀ x, Graph (n x)}

theorem Matrix.optional (a : Matrix R G) (e : Easy R k) :
    Raw R (fun x => bypassWire s (G x) (k x)) := by
  simp only [bypass_eq]
  have b := a.net s e
  refine ⟨b.column (demand R),?_⟩
  apply flat_of (n:=fun x => Line.length (Reduction.net s (G x) (k x)).Id)
    (b.count.mul (num _ 2))
  intro T V p h i m
  exact ((b.pull h).requests (h a.size.succ) m).congr fun x => req_spec (word _ _ _) (i x)

theorem Matrix.forced (a : Matrix R G) (e : Easy R k) :
    Raw R (fun x => mandatoryWire s (G x) (k x)) := (a.optional s e).expand s

theorem Easy.fee {i : D → ℕ} (a : Easy R i) : Easy R (fun x => s.fee (i x)) :=
  (a.eq (num _ s.a)).ite (num _ s.ca) (num _ s.cb)

theorem Matrix.fees (a : Matrix R G) (e : Easy R k) :
    Easy R (fun x => (path s (G x) (k x)).allFees s) :=
  (a.net s e).sum (f:=fun _ _ j => s.fee j.d) (fun {_ _ _} _ {_ _} _ c => c.d.fee s)

theorem Easy.capacity (e : Easy R k) : Easy R (fun x => cap s (k x)) := e.mul (num _ s.L)

theorem Matrix.budget (a : Matrix R G) (e : Easy R k) :
    Easy R (fun x => optionalBudget s (G x) (k x)) :=
  ((num _ 2).mul (a.fees s e)).sub (a.target s e)

theorem unFees {I : Type} [Fintype I] (L : Line I) :
    L.allFees s=∑ i,s.fee (L.size i) := rfl
theorem unBudget {I : Type} [Fintype I] (L : Line I) (Z : ℕ) :
    L.budget s Z=2*L.allFees s-Z := rfl

theorem all_pad {I : Type} [Fintype I] (L : Line I) :
    (L.pad s).allFees s=L.allFees s + Line.guardValue I s := by
  simp only [Line.pad,unFees,Line.More,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Spec.fee_b,Line.guardValue,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem Matrix.guardBudget (a : Matrix R G) (e : Easy R k) :
    Easy R (fun x => forcedBudget s (G x) (k x)) := by
  simp only [forcedBudget,unBudget,all_pad]
  have z := ((a.net s e).count.mul (num _ 2)).mul (num _ s.cb)
  exact ((num _ 2).mul ((a.fees s e).add z)).sub ((a.target s e).add z)

end
end Twin.Poly
