import Twin.AmountTarget

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {N M : Net} {p q : N.Pick} {r u' : M.Pick}

def alternate (s : Spec) (N : Net) (T : ℕ) (p q : N.Pick) (d : ℕ) :=
  Gap.Contrast s d ⟨N,p,q⟩ T

abbrev shift (N : Net) (k : ℕ) : Net where
  Id := N.Id
  job i := let a := N.job i; ⟨k+a.l,a.i,k+a.r,a.j,a.d⟩
  num := N.num

theorem forward (N : Net) (p : N.Pick) (k t : ℕ) :
    (shift N k).level p t=if k≤t then N.level p (t-k) else 0 := by
  split
  next g =>
    unfold Net.level Net.eval
    apply sum_congr rfl
    intro i _
    change (if p i then (if k+(N.job i).l≤t ∧ t<k+(N.job i).r then (N.job i).d else 0)
      else 0)=_
    simp only [show (k+(N.job i).l≤t ∧ t<k+(N.job i).r) ↔
      ((N.job i).l≤t-k ∧ t-k<(N.job i).r) by omega]
  apply Net.eval_zero
  intro i
  exact if_neg (by change ¬ (k+(N.job i).l≤t ∧ t<k+(N.job i).r);omega)

theorem moved (h : alternate s N T p q d) (k : ℕ) :
    alternate s (shift N k) (T+k) p q d := by
  have b := h.time
  refine ⟨by omega,⟨⟨?_,h.ok.good.cols,h.ok.good.sizes,?_⟩,h.ok.posts⟩,
    h.charge,?_,?_⟩
  · intro i
    have f : (N.job i).l<(N.job i).r ∧ (N.job i).r≤T := (h.ok.good.bounds i).2
    change 0≤k+(N.job i).l ∧ k+(N.job i).l<k+(N.job i).r ∧ k+(N.job i).r≤T+k
    omega
  · intro i
    change k+(N.job i).r-(k+(N.job i).l)=s.time (N.job i).d
    rw [Nat.add_sub_add_left]
    exact h.ok.good.span i
  · intro t l
    change (shift N k).level q t≤(shift N k).level p t
    rw [forward,forward]
    split
    · exact h.rows _ (by omega)
    exact le_rfl
  change (shift N k).level q _ < (shift N k).level p _
  rw [forward,forward,if_pos (by omega),if_pos (by omega),show T+k-1-k=T-1 by omega]
  exact h.last

def both (p : N.Pick) (r : M.Pick) : (N.plus M).Pick := Sum.elim p r

theorem wage (s : Spec) (p : N.Pick) (r : M.Pick) :
    (N.plus M).gain s (both p r)=N.gain s p+M.gain s r := gain_add ..

theorem across (p : N.Pick) (r : M.Pick) (t : ℕ) :
    (N.plus M).level (both p r) t=N.level p t+M.level r t := Net.level_plus ..

theorem twin (a : alternate s N T p q d) (b : Gap.Pair.Straight M s T)
    (r : M.Pick) : alternate s (N.plus M) T (Sum.elim p r) (Sum.elim q r) d := by
  refine ⟨a.time,Gap.Pair.straight_add a.ok b,?_,?_,?_⟩
  · exact (wage s p r).trans (((congrArg (·+M.gain s r) a.charge).trans
      (add_right_comm ..)).trans (congrArg (·+d) (wage s q r).symm))
  · intro t h
    exact (across q r t).le.trans ((Nat.add_le_add_right (a.rows t h) (M.level r t)).trans
      (across p r t).ge)
  exact (across q r _).trans_lt ((Nat.add_lt_add_right a.last (M.level r _)).trans_eq
    (across p r _).symm)

theorem twinRight (a : alternate s N T p q d) (b : Gap.Pair.Straight M s T)
    (r : M.Pick) : alternate s (M.plus N) T (both r p) (both r q) d := by
  refine ⟨a.time,Gap.Pair.straight_add b a.ok,?_,?_,?_⟩
  · exact (wage s r p).trans (((congrArg (M.gain s r+·) a.charge).trans
      (add_assoc ..).symm).trans (congrArg (·+d) (wage s r q).symm))
  · intro t h
    exact (across r q t).le.trans ((Nat.add_le_add_left (a.rows t h) (M.level r t)).trans
      (across r p t).ge)
  exact (across r q _).trans_lt ((Nat.add_lt_add_left a.last (M.level r _)).trans_eq
    (across r p _).symm)

end
end Twin.Amount
