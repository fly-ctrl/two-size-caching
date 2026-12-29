import Twin.PacePayload

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure PortFast (R : D → Env) (a : D → Port) : Prop where
  tile : Easy R (fun x => (a x).tile)
  key : Easy R (fun x => (a x).key)
structure HeadFast (R : D → Env) (a : D → Head) : Prop where
  state : Easy R (fun x => (a x).state)
  ip : Easy R (fun x => (a x).ip)
  port : PortFast R (fun x => (a x).port)
structure BoxFast (R : D → Env) (a : D → Box) : Prop where
  info : HeadFast R (fun x => (a x).info)
  data : Easy R (fun x => (a x).data)

theorem port_iff (a b : Port) : a=b ↔ a.tile=b.tile ∧ a.key=b.key := by
  cases a;cases b;simp
theorem head_iff (a b : Head) :
    a=b ↔ a.state=b.state ∧ a.ip=b.ip ∧ a.port=b.port := by
  cases a;cases b;simp
theorem box_iff (a b : Box) : a=b ↔ a.info=b.info ∧ a.data=b.data := by
  cases a;cases b;simp

theorem PortFast.eq {a b : D → Port} (u : PortFast R a) (v : PortFast R b) :
    Fast R (fun x => a x=b x) :=
  ((u.tile.eq v.tile).and (u.key.eq v.key)).congr fun _ => (port_iff _ _).symm

theorem HeadFast.eq {a b : D → Head} (u : HeadFast R a) (v : HeadFast R b) :
    Fast R (fun x => a x=b x) :=
  ((u.state.eq v.state).and ((u.ip.eq v.ip).and (u.port.eq v.port))).congr
    fun _ => (head_iff _ _).symm

theorem BoxFast.eq {a b : D → Box} (u : BoxFast R a) (v : BoxFast R b) :
    Fast R (fun x => a x=b x) :=
  ((u.info.eq v.info).and (u.data.eq v.data)).congr fun _ => (box_iff _ _).symm

theorem PortFast.ite {a b : D → Port} {P : D → Prop} [∀ x, Decidable (P x)] (g : Fast R P)
    (u : PortFast R a) (v : PortFast R b) :
    PortFast R (fun x => if P x then a x else b x) := by
  refine ⟨(g.ite u.tile v.tile).congr ?_,(g.ite u.key v.key).congr ?_⟩ <;>
    intro x <;> split <;> rfl

theorem getBox {p : D → Seed} (v : View Seed.env R p) {z : D → ℕ} (a : Easy R z) :
    BoxFast R (fun x => (p x).getBox (z x)) := by
  have e := (v Seed.len).succ
  have b := v Seed.magnitude
  have k := v Seed.blocks
  have m := a.div e
  have l := m.div k
  have h := l.div b
  exact ⟨⟨h.div b,a.mod e,m.mod k,l.mod b⟩,h.mod b⟩

end Desk

end
end Twin.Pace

