import Twin.PaceSchemeBack

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
variable {A : D → Scheme}

structure Readable (R : D → Env) (A : D → Scheme) : Prop where
  lanes : Easy R (fun x => (A x).lanes)
  labels : Easy R (fun x => (A x).labels)
  steps : Easy R (fun x => (A x).steps)
  localTest : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t i z : T → ℕ⦄, Easy V t → Easy V i → Easy V z →
      Fast V (fun x => (A (p x)).localTest (t x) (i x) (z x))
  across : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t i z j y : T → ℕ⦄, Easy V t → Easy V i → Easy V z → Easy V j → Easy V y →
      Fast V (fun x => (A (p x)).across (t x) (i x) (z x) (j x) (y x))
  step : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t i z j y : T → ℕ⦄, Easy V t → Easy V i → Easy V z → Easy V j → Easy V y →
      Fast V (fun x => (A (p x)).step (t x) (i x) (z x) (j x) (y x))

namespace Readable
variable (u : Readable R A) {p : D' → D} (v : View R S p)
    {i j : ∀ x, (A (p x)).street}
include u

theorem size : Easy R (fun x => (A x).size) :=
  u.steps.succ.mul (u.lanes.mul u.labels)

include v
theorem layer (e : Easy S (fun x => (i x).val)) :
    Easy S (fun x => (A (p x)).layer (i x)) :=
  e.div (v (u.lanes.mul u.labels))

theorem lane (e : Easy S (fun x => (i x).val)) :
    Easy S (fun x => ((A (p x)).lane (i x)).val) :=
  (e.mod (v (u.lanes.mul u.labels))).div (v u.labels)

theorem symbol (e : Easy S (fun x => (i x).val)) :
    Easy S (fun x => (A (p x)).symbol (i x)) :=
  (e.mod (v (u.lanes.mul u.labels))).mod (v u.labels)

theorem compare (e : Easy S (fun x => (i x).val)) (f : Easy S (fun x => (j x).val)) :
    Fast S (fun x => (A (p x)).testPair (i x) (j x)) := by
  have a := u.layer v e
  have y := u.lane v e
  have z := u.symbol v e
  exact (u.localTest v a y z).and (((a.eq (u.layer v f)).imp
    (u.across v a y z (u.lane v f) (u.symbol v f))).and
    ((a.succ.eq (u.layer v f)).imp (u.step v a y z (u.lane v f) (u.symbol v f))))

omit v in
theorem source : Source R (k:=fun x => (A x).lanes) (v:=fun x => (A x).size)
    (fun x => (A x).graph) := by
  refine ⟨u.lanes,fun {_ _ _} h _ e => u.layer h e,fun {_ _ _} h _ e => u.lane h e,
    u.size,?_⟩
  intro T V q h a b g f
  exact ((u.compare h g f).and (u.compare h f g)).congr
    fun _ => by simp [Scheme.graph]

end Readable

end
end Twin.Pace

