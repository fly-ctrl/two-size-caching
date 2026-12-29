import Twin.RelayLookup

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {F : D → File} {w : D → ℕ → ℕ} {t i : E → ℕ}

theorem Lookup.packing (a : Lookup R w) (g : Reader R F) (b : Bool) :
    Fast R (fun x => Relay.packing (F x) b (w x)) := by
  unfold Relay.packing
  apply Fast.and
  · apply g.m.all
    intro T V p h t k
    apply (h g.n).all
    intro T' V' q u i e
    have l := h.thenView u
    have y := a l e
    have z := g.size l e
    exact (a.ask g b l (u k) e).imp (((y.mod z).zero.congr fun _ =>
      Nat.dvd_iff_mod_eq_zero.symm).and ((y.add z).le (l g.cap)))
  apply g.m.all
  intro T V p h t k
  apply (h g.n).all
  intro T' V' q u i e
  apply (u (h g.n)).all
  intro T'' V'' r v j z
  have l := (h.thenView u).thenView v
  have y := v e
  have c := v (u k)
  have f := a l y
  have d := a l z
  exact (y.ne z).imp ((a.ask g b l c y).imp ((a.ask g b l c z).imp
    (((f.add (g.size l y)).le d).or ((d.add (g.size l z)).le f))))

theorem Lookup.inspect (a : Lookup R w) (g : Reader R F) (s : Spec) (b : Bool) :
    Fast R (fun x => Relay.inspect (F x) s b (w x)) :=
  (a.history g b).and ((a.packing g b).and ((a.total g s).le g.bound))

theorem read_bits {x : D → Data} (y : Poly.Bits R x) :
    Reader R (fun i => decode (x i)) := by
  have u := y.unpack
  have c := u.drop (num _ 3)
  have d := u.atIndex (num _ 2)
  exact ⟨⟨c.take d,c.drop d⟩,u.atIndex (num _ 0),u.atIndex (num _ 1)⟩

theorem ordinary : Poly.Bits Counter.oracle Counter.Input.data := by
  have h := Counter.base (View.id Counter.oracle)
  refine ⟨h.easy raw.len,?_⟩
  intro T V p v i e
  exact ((h.input v e.succ).eq (num _ 1)).congr fun x => by
    change (if flag (p x).data (i x) then 1 else 0)=1 ↔ _
    simp

end
end Twin.Relay

