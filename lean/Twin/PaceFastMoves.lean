import Twin.PaceFastHeads

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {p : D → Seed} (v : View Seed.env R p)

theorem stepMove {f : D → ℕ} (a : Easy R f) (d : ℕ) :
    Easy R (fun x => TM.move (f x) d) :=
  (test R (d=0)).ite a ((test R (d=1)).ite (a.sub (num _ 1)) a.succ)

include v
variable {a : D → Port}
theorem forward (e : PortFast R a) :
    PortFast R (fun x => (p x).right (a x)) := by
  have h := (num R 2).mul e.key
  exact PortFast.ite (h.eq (v Seed.magnitude)) ⟨e.tile.succ,num _ 1⟩ ⟨e.tile,h⟩
theorem back (e : PortFast R a) :
    PortFast R (fun x => (p x).leftward (a x)) :=
  PortFast.ite (e.key.eq (num _ 1))
    (PortFast.ite e.tile.zero e ⟨e.tile.sub (num _ 1),(v Seed.magnitude).div (num _ 2)⟩)
    ⟨e.tile,e.key.div (num _ 2)⟩
theorem change (e : PortFast R a) (d : ℕ) :
    PortFast R (fun x => (p x).advance (a x) d) :=
  PortFast.ite (test R (d=0)) e
    (PortFast.ite (test R (d=1)) (back v e) (forward v e))

theorem follow {a : D → Head} (e : HeadFast R a) (r : Rule) :
    HeadFast R (fun x => nextHead (p x) (a x) r) :=
  ⟨num _ _,stepMove e.ip _,change v e.port _⟩

theorem transfer {a b : D → Box} (e : BoxFast R a) (g : BoxFast R b) (r : Rule) :
    Fast R (fun x => Machine.switch (p x) (a x) (b x) r) := by
  have k := e.info.port.key
  have m := (e.data.div k).mod (num _ 2)
  have d := (e.data.add (k.mul (num _ r.write.toNat))).sub (k.mul m)
  exact (e.info.state.eq (num _ _)).and (((Seed.on_tape v e.info.ip).eq (num _ _)).and
    ((m.eq (num _ _)).and ((g.info.eq (follow v e.info r)).and (g.data.eq d))))

end Desk

end
end Twin.Pace

