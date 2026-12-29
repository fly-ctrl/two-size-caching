import Twin.PaceObserve

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

theorem Observe.readable {G : Grid D} {L : D → ℕ → ℕ → Prop} (u : Observe R G L) :
    Readable R (fun x => (survey G L x).system) := by
  refine ⟨u.cap.succ,u.radix.mul (u.radix.mul u.radix),u.slots.succ,?_,?_,?_⟩
  · intro T V p v t i z a b c
    have e := u.used v c
    have m := u.total v c
    have k := (b.eq (v u.cap)).imp (e.le (v u.cap))
    have d := b.zero.imp ((a.eq (v u.slots)).imp ((v u.target).le m))
    have q := b.zero.imp (e.eq (u.base v a))
    have r := b.zero.imp (a.zero.imp m.zero)
    exact (u.legal.pull v).and ((u.occupied v a b (u.name v c)).and
      (q.and (r.and (k.and d))))
  · intro T V p v t i z j y a b c d e
    have n := u.name v c
    have q := (n.lt (v u.width)).imp (n.ne (u.name v e))
    have r := (u.used v e).eq ((u.used v c).add (u.extraLoad v a n))
    have k := (u.total v e).eq ((u.total v c).add (u.earn v a n))
    exact q.and ((b.succ.eq d).imp (r.and k))
  intro T V p v t i z j y a b c d e
  have k := (b.eq d).imp (u.follows v a (u.name v c) (u.name v e))
  exact k.and ((b.eq (v u.cap)).imp (d.zero.imp ((u.total v e).eq (u.total v c))))

theorem Observe.layers {G : Grid Data} {L : Data → ℕ → ℕ → Prop} (u : Observe tape G L)
    (h : ∀ x, G.legal x → Nonempty (survey G L x).Geometry)
    {B : Language} (e : ∀ x, B x ↔ G.yes x) : Layers (fun x => G.cap x+1) B := by
  refine ⟨_,u.readable,?_⟩
  intro x
  exact ⟨rfl,Nat.succ_pos _,Nat.succ_pos _,(e x).trans (Slab.iff_system (A:=survey G L x) (h x))⟩

end
end Twin.Pace
