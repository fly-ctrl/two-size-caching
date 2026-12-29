import Twin.RelaySequence

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {s : Spec} {t : D → ℕ} {F : ∀ x,Formula (n x)} {G : ∀ x,Source (n x)}

theorem schedule (s : Spec) (σ : Bool) {es : ∀ x,List (Triple (n x))}
    {A : ∀ x,Block s (Cols (n x))}
    (a : ∀ x,Mist.Ink (A x) (capacity s (n x)) (Mist.middle s (n x))
      (Capsule.stop s (n x)) .frozen)
    (b : Easy R n) (k : Easy R t) (g : Layers R es)
    (endPart : Roll R (fun x => sheet (a x) (t x+(es x).length*(3*days s)))) :
    Roll R (fun x => sheet (Mist.through s σ (a x) (es x)) (t x)) := by
  intro T V q y f h
  simp only [sum_steps]
  apply Easy.add
  · apply (y g.len).collect
    intro E U p v i e
    have l := y.thenView v
    exact (three (e:=fun x => (es (q (p x))).get (i x)) s σ (l b)
      (g.atIndex l i e) ((l k).add (e.mul (num _ (3*days s))))).on
        ((h.pull v).post (e.mul (l (number s b))))
  exact endPart y (h.post (y (g.len.mul (number s b))))

theorem assemble (s : Spec) (b : Easy R n) (m : Layers R (fun x => (F x).neg))
    (l : Layers R (fun x => (F x).pos)) :
    Roll R (fun x => sheet (Mist.chain s (F x)) 0) := by
  have t₁ := num R (0+s.time (each s false))
  have t₂ := t₁.add (m.len.mul (num _ (3*days s)))
  have t₃ := t₂.add (l.len.mul (num _ (3*days s)))
  have p := schedule s true (fun x => Mist.terminal s (n x)) b t₂ l (tail s b t₃)
  have d := schedule s false (fun x => Mist.through s true (Mist.terminal s (n x)) (F x).pos)
    b t₁ m p
  exact (anchor s true 0 b (num _ 0)).join d

theorem direct (s : Spec) (b : Easy R n) (a : Table R G) :
    Roll R (fun x => sheet (Mist.chain s (CNF.build (G x))) 0) := by
  obtain ⟨u,v,w⟩ := a.levels b
  exact assemble s (F:=fun x => CNF.build (G x)) u v w

theorem machine (s : Spec) {d} {L : Check D d} (g : Uniform R L) :
    Roll R (fun x => sheet (Mist.chain s (CNF.build (rows L x))) 0) :=
  direct s (slots_value g) (uniform g)

end
end Twin.Relay

