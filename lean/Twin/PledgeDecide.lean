import Twin.PledgeAssignment

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {F : D → File} {w : D → ℕ → ℕ}

theorem fitted (g : Reader R F) (a : Lookup R w) :
    Fast R (fun x => fit (F x) (w x)) := by
  unfold fit
  apply Fast.and
  · apply g.n.all
    intro T V p h i e
    have y := a h e
    have z := g.size h e
    have r := y.sub (num _ 1)
    exact ((num _ 0).lt y).imp (((r.mod z).zero.congr fun _ =>
      Nat.dvd_iff_mod_eq_zero.symm).and ((r.add z).le (h g.cap)))
  apply g.n.all
  intro T V p h i e
  apply (h g.n).all
  intro U J q v j f
  have l := h.thenView v
  have k := v e
  have r := a l k
  have d := a l f
  have o := r.sub (num _ 1)
  have y := d.sub (num _ 1)
  have x := (g.endpt l false k).lt (g.endpt l true f)
  have m := (g.endpt l false f).lt (g.endpt l true k)
  have z := ((o.add (g.size l k)).le y).or ((y.add (g.size l f)).le o)
  exact (k.ne f).imp (((num _ 0).lt r).imp (((num _ 0).lt d).imp (x.imp (m.imp z))))

theorem charged_value (s : Spec) (g : Reader R F) (a : Lookup R w) :
    Easy R (fun x => paid (F x) s (w x)) := by
  unfold paid
  apply g.n.collect
  intro T V p h i e
  exact ((num _ 0).lt (a h e)).ite ((g.size h e).fee s) (num _ 0)

open Counter
def judge (s : Spec) (x : Counter.Input) :=
  (decode x.data).code=x.data ∧ testPath (decode x.data) s (Relay.values x)

theorem tested (s : Spec) : Fast oracle (judge s) := by
  have g := read_bits Relay.ordinary
  have v : Lookup oracle values := by
    intro T V p h i e
    have k := (h g.cap).succ
    unfold values blockAt sumTo
    apply k.collect
    intro T' V' q y j u
    exact Counter.guess (h.thenView y) (u.add (y (k.mul e)))
  exact (g.code.equal Relay.ordinary).and ((g.full s).and
    ((g.m.eq (g.n.mul (num _ 2))).and ((g.word s).and
      ((fitted g v).and (g.bound.le (charged_value s g v))))))

theorem member (s : Spec) : TM.NP (rooms s) := by
  apply Relay.accepts (tested s)
  intro x
  unfold rooms language
  rw [layout_iff]
  constructor
  · rintro ⟨e,w,p,h⟩
    obtain ⟨g,rfl⟩ := gather p
    exact ⟨g,e,h⟩
  rintro ⟨g,e,h⟩
  exact ⟨e,_,blockAt_le _ _,h⟩

end
end Twin.Pledge

