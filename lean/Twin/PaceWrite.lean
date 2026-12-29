import Twin.PaceFile

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Series Reduction Sequence
variable {n k r : D → ℕ} {F : ∀ x, ℕ → Graph (n x)}

namespace Periods
variable (s : Spec) (c : Periods R F) (a : Easy R k) (b : Easy R r)
include c a b

theorem column (l : Bool) :
    Flat R (fun x => List.ofFn (fun i =>
      (route s (F x) (k x) (r x)).atTime
        (((network s (F x) (k x) (r x)).num.bij.symm i),l))) := by
  have z := c.read s a b
  simp only [route,moment_eq]
  exact z.column (z.moment c.size.succ l)

theorem word : Raw R (fun x => output s (F x) (k x) (r x)) := by
  have e (x) : output s (F x) (k x) (r x) =
      Wire.encode (indices s (F x) (k x) (r x)).input
        (network s (F x) (k x) (r x)).num :=
    (valid s (F x) (k x) (r x)).emit_eq
  rw [funext e]
  have v := c.read s a b
  refine ⟨v.column (demand R),?_⟩
  apply flat_of (n:=fun x => Line.length (network s (F x) (k x) (r x)).Id)
    (v.count.mul (num _ 2))
  intro T V p h i m
  exact ((v.pull h).requests (h c.size.succ) m).congr
    fun x => req_spec (indices _ _ _ _) (i x)

theorem fees : Easy R (fun x => (route s (F x) (k x) (r x)).allFees s) :=
  (c.read s a b).sum (f:=fun _ _ j => s.fee j.d) (fun {_ _ _} _ {_ _} _ z => z.d.fee s)

theorem writer (w : Want) :
    Reader R (fun x => result s (F x) (k x) (r x) w) := by
  cases w with
  | path =>
    exact ⟨⟨(c.read s a b).column (demand R),
      (c.column s a b false).app (c.column s a b true)⟩,a.capacity s,c.target s a b⟩
  | cache m =>
    have v := c.fees s a b
    cases m
    · exact ⟨c.word s a b,a.capacity s,((num R 2).mul v).sub (c.target s a b)⟩
    refine ⟨(c.word s a b).expand s,(a.capacity s).add (num _ s.b),?_⟩
    simp only [result,Series.full,unBudget,all_pad]
    have z := ((c.read s a b).count.mul (num _ 2)).mul (num _ s.cb)
    exact ((num _ 2).mul (v.add z)).sub ((c.target s a b).add z)
end Periods

end
end Twin.Pace
