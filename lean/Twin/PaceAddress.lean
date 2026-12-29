import Twin.PaceExecute

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Scan
variable {A : D → Scheme} (b : Readable R A)
include b
theorem square_easy : Easy R (fun x => square (A x)) := b.lanes.mul b.lanes
theorem period_easy : Easy R (fun x => period (A x)) := b.lanes.add
  ((square_easy b).add (square_easy b))

variable {p : D' → D} (v : View R S p) {n : D' → ℕ} (e : Easy S n)
include v e
theorem time_easy : Easy S (fun x => time (A (p x)) (n x)) :=
  e.div (v (period_easy b))
theorem phase_easy : Easy S (fun x => phase (A (p x)) (n x)) :=
  e.mod (v (period_easy b))
theorem offset_easy : Easy S (fun x => offset (A (p x)) (n x)) :=
  (phase_easy b v e).sub (v b.lanes)
theorem earlier_fast : Fast S (fun x => earlier (A (p x)) (n x)) :=
  (v (square_easy b)).le (offset_easy b v e)
theorem pair_easy : Easy S (fun x => pair (A (p x)) (n x)) :=
  (earlier_fast b v e).ite ((offset_easy b v e).sub (v (square_easy b))) (offset_easy b v e)
theorem row_easy : Easy S (fun x => row (A (p x)) (n x)) :=
  (pair_easy b v e).div (v b.lanes)
theorem col_easy : Easy S (fun x => col (A (p x)) (n x)) :=
  (pair_easy b v e).mod (v b.lanes)
theorem reading_easy : Easy S (fun x => reading (A (p x)) (n x)) :=
  (earlier_fast b v e).ite ((time_easy b v e).sub (num _ 1)) (time_easy b v e)
theorem address_easy : Easy S (fun x => address (A (p x)) (n x)) := by
  have c := phase_easy b v e
  exact ((c.lt (v b.lanes)).ite c (col_easy b v e)).add
    ((v b.lanes).mul ((time_easy b v e).mod (num _ 2)))
theorem lookup_easy : Easy S (fun x => lookup (A (p x)) (n x)) :=
  ((phase_easy b v e).lt (v b.lanes)).ite (address_easy b v e)
    ((row_easy b v e).add ((v b.lanes).mul ((reading_easy b v e).mod (num _ 2))))

omit e v in
theorem access : Accessible R (fun x => machine (A x)) := by
  refine ⟨(num _ 2).mul b.lanes,b.labels.succ,(period_easy b).mul b.steps.succ,
    fun {_ _ _} h {_ _} u _ => address_easy b h u,
    fun {_ _ _} h {_ _} u _ => lookup_easy b h u,?_⟩
  intro T V p h n r a y s z u _ g f _ j
  have t := time_easy b h u
  have i := phase_easy b h u
  have d := (i.lt (h b.lanes)).imp ((j.lt (h b.labels)).and (b.localTest h t i j))
  have v := earlier_fast b h u
  have p₁ := row_easy b h u
  have p₂ := col_easy b h u
  have m := v.not.imp ((p₁.ne p₂).imp (b.across h t p₁ f p₂ g))
  have k := v.imp (t.zero.not.imp (b.step h (t.sub (num _ 1)) p₁ f p₂ g))
  exact d.and (((h b.lanes).le i).imp ((j.eq g).and (m.and k)))
end Scan

end RAM

end
end Twin.Pace

