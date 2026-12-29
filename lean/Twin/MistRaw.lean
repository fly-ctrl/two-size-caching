import Twin.MistGlue

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {A : Capsule.Board} {s : Spec} {w T C : ℕ} {x : Vector A.N}
    (h : A.N.Good s w 0 T)

def covers (A : Capsule.Board) (w k : ℕ) (i : A.N.Id) :=
  A.lo w i≤k ∧ k<A.hi w i
instance (A : Capsule.Board) (w k : ℕ) (i) : Decidable (covers A w k i) := by
  unfold covers;infer_instance

def amount (A : Capsule.Board) (w : ℕ) (x : Vector A.N) (k : ℕ) :=
  ∑ i, if covers A w k i then x i else 0


theorem ledger_eq {N : Net} (a : N.Good s w 0 T)
    (f : Vector N) {t : ℕ} (t0 : 0<t) (r : ℕ) :
    N.amount f t r + outgoing N f t r =
      N.across f (t-1) + incoming N f t r := by
  unfold Net.amount Net.across
  rw [outgoing,incoming,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have b := a.bounds i
  simp only [Net.visible]
  grind

include h in
theorem across (p : Saturated A.N x C 0 T) (m : Screen A x) (t r : ℕ) :
    A.N.amount x t r≤C := by
  by_cases t0 : t=0
  · subst t
    have j : A.N.across x 0 ≤ C := by
      by_cases a : (0:ℕ)<T
      · exact (p.daily _ le_rfl a).le
      have d := blank h x 0 (.inr (by omega))
      rw [d]
      exact Nat.cast_nonneg _
    unfold Net.amount
    unfold Net.across at j
    refine le_trans (sum_le_sum ?_) j
    intro i _
    have y := m.box i
    have e := h.bounds i
    split
    next z =>
      unfold Net.visible at z
      rw [if_pos (by omega)]
    split
    · exact y.1
    exact le_rfl
  by_cases e : t≤T
  · have g := ledger_eq h x (by omega : 0<t) r
    have a := p.daily (t-1) (by omega) (by omega)
    have b : incoming A.N x t r ≤ outgoing A.N x t r := by
      rcases e.eq_or_lt with eq|lt
      · rw [no_in h _ _ _ (.inr eq.ge)]
        apply sum_nonneg
        intro i _
        split
        · exact (m.box i).1
        exact le_rfl
      exact p.swing t (by omega) lt r
    linarith
  have q : A.N.amount x t r=0 := by
    apply sum_eq_zero
    intro i _
    have := h.bounds i
    apply if_neg
    unfold Net.visible
    omega
  rw [q]
  exact Nat.cast_nonneg _

include h in
theorem index (t r : ℕ) (e : r≤w) (i : A.N.Id) :
    covers A w (t*(w+1)+r) i ↔ Net.visible (A.N.job i) t r := by
  unfold covers Capsule.Board.lo Capsule.Board.hi Net.visible
  have := Capsule.Board.radix_le (k:=(A.N.job i).r) (q:=t) (h.cols i).2 e
  rw [Capsule.Board.radix_le (h.cols i).1 e]
  omega

include h in
theorem measured (p : Saturated A.N x C 0 T) (m : Screen A x) (k : ℕ) :
    amount A w x k≤C := by
  let t := k/(w+1)
  let r := k%(w+1)
  have e : k=t*(w+1)+r := (Nat.div_add_mod' k (w+1)).symm
  have z : r≤w := Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos w))
  have g : amount A w x k=A.N.amount x t r := by
    unfold amount Net.amount
    rw [e]
    simp only [index h t r z]
  rw [g]
  exact across h p m _ _

end
end Twin.Mist
