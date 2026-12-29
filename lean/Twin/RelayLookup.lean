import Twin.RelayInspect

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {F : D → File} {w : D → ℕ → ℕ} {t i : E → ℕ}

def Lookup (R : D → Env) (w : D → ℕ → ℕ) :=
  ∀ ⦃E : Type⦄ ⦃S : E → Env⦄ ⦃p : E → D⦄, View R S p →
    ∀ ⦃i : E → ℕ⦄,Easy S i → Easy S (fun x => w (p x) (i x))

theorem Lookup.mark (a : Lookup R w) (g : Reader R F) (h : View R S p)
    (k : Easy S t) (d : Easy S i) :
    Fast S (fun x => Relay.mark (F (p x)) (w (p x)) (t x) (i x)) :=
  (a h (d.add ((h g.n).mul k.succ))).eq (num _ 1)

theorem Lookup.ask (a : Lookup R w) (g : Reader R F) (b : Bool) (h : View R S p)
    (k : Easy S t) (d : Easy S i) :
    Fast S (fun x => Relay.ask (F (p x)) b (w (p x)) (t x) (i x)) :=
  ((Poly.test S (b=true)).and (d.eq (g.sym h k))).or (a.mark g h k.succ d)

theorem Lookup.volume (a : Lookup R w) (g : Reader R F) (b : Bool) (h : View R S p)
    (k : Easy S t) : Easy S (fun x => Relay.volume (F (p x)) b (w (p x)) (t x)) := by
  unfold Relay.volume
  apply (h g.n).collect
  intro T V q u i d
  exact (a.ask g b (h.thenView u) (u k) d).ite (g.size (h.thenView u) d) (num _ 0)

theorem Lookup.total (a : Lookup R w) (g : Reader R F) (s : Spec) :
    Easy R (fun x => Relay.total (F x) s (w x)) := by
  unfold Relay.total
  apply g.m.collect
  intro T V p h t k
  have f := g.sym h k
  exact (a.mark g h k f).ite (num _ 0) ((g.size h f).fee s)

theorem Lookup.history (a : Lookup R w) (g : Reader R F) (b : Bool) :
    Fast R (fun x => Relay.history (F x) b (w x)) := by
  unfold Relay.history
  refine Fast.and (g.n.all ?_) (Fast.and (g.m.all ?_) (g.m.all ?_))
  · intro T V p h i d
    exact (a.mark g h (num _ 0) d).not
  · intro T V p h t k
    apply (h g.n).all
    intro T' V' q u i d
    have l := h.thenView u
    exact (a.mark g l (u k).succ d).imp ((d.eq (g.sym l (u k))).or (a.mark g l (u k) d))
  intro T V p h t k
  exact (a.volume g b h k).le (h g.cap)

end
end Twin.Relay

