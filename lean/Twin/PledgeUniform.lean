import Twin.PledgeSeries

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

open Capsule.CNF

theorem terminal (s : Spec) (a : Easy R n) (k : Easy R t) :
    Entries R (fun x => close s (n x)) t :=
  (basic s true false (columns a) (occupied s a false 2) k).next
    (plain s false false (columns a) (band a false 2) (occupied s a false 2)
      (k.add (num _ (s.time (each s true)))))

theorem schedule (s : Spec) (σ : Bool) {es : ∀ x,List (Triple (n x))}
    {A : ∀ x,Block s (Cols (n x))} (a : ∀ x,Plan (A x))
    (b : Easy R n) (k : Easy R t) (g : Layers R es)
    (endPart : Entries R a (fun x => t x+(es x).length*(3*days s))) :
    Entries R (fun x => run (initial (n x)) (a x) σ (es x)) t := by
  intro T V q y f h
  simp only [sum_steps]
  apply Easy.add
  · apply (y g.len).collect
    intro E U p v i e
    have l := y.thenView v
    exact Roll.on (three_print (e:=fun x => (es (q (p x))).get (i x)) s σ (l b)
      (g.atIndex l i e) ((l k).add (e.mul (num _ (3*days s)))))
        ((h.pull v).post (e.mul (l (number s b))))
  exact endPart y (h.post (y (g.len.mul (number s b))))

theorem assemble (s : Spec) {F : ∀ x,Formula (n x)} (b : Easy R n)
    (m : Layers R (fun x => (F x).neg)) (l : Layers R (fun x => (F x).pos)) :
    Entries R (fun x => write s (F x) (initial (n x))) (fun _ => 0) := by
  have t₁ := num R (0+s.time (each s false))
  have t₂ := t₁.add (m.len.mul (num _ (3*days s)))
  have t₃ := t₂.add (l.len.mul (num _ (3*days s)))
  have p := schedule s true (fun x => close s (n x)) b t₂ l (terminal s b t₃)
  have d := schedule s false
    (fun x => run (initial (n x)) (close s (n x)) true (F x).pos) b t₁ m p
  exact (plain s false false (columns b) (band b true 0) (occupied s b true 0) (num _ 0)).next d

theorem uniform (s : Spec) {G : ∀ x,Source (n x)} (b : Easy R n) (a : Relay.Table R G) :
    Flat R (fun x => answer s (G x)) := by
  obtain ⟨u,v,w⟩ := a.levels b
  have l := assemble (F:=fun x => CNF.build (G x)) s u v w
  have p := Roll.fields l (f:=fun _ _ _ _ z => z)
    (fun {_ _ _} _ {_ _ _ _} _ _ _ m => m)
  unfold answer roll
  simp only [Number.list_eq]
  exact p

end
end Twin.Pledge

