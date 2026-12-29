import Twin.PaceInfer

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure Observe (R : D → Env) (G : Grid D) (L : D → ℕ → ℕ → Prop) : Prop extends Visible R G where
  live : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t i : T → ℕ⦄, Easy V t → Easy V i → Fast V (fun x => L (p x) (t x) (i x))

def survey (G : Grid D) (L : D → ℕ → ℕ → Prop) (x : D) := Slab.atGrid G x (L x)
namespace Observe
open Classical
variable {G : Grid D} {L : D → ℕ → ℕ → Prop} (u : Observe R G L)
    {p : D' → D} (v : View R S p)
    {t i j z : D' → ℕ}
include u
theorem radix : Easy R (fun x => (survey G L x).radix) := by
  have h : Easy R (fun x => ∑ j : Fin (G.width x), G.profit x j.val) :=
    u.width.collect fun v _ e => u.profit v e
  exact ((u.width.add u.cap).add h).succ
include v
theorem name (e : Easy S z) : Easy S (fun x => (Card.parse (survey G L (p x)).radix (z x)).name) :=
  e.mod (v u.radix)
theorem used (e : Easy S z) : Easy S (fun x => (Card.parse (survey G L (p x)).radix (z x)).used) :=
  (e.div (v u.radix)).mod (v u.radix)
theorem total (e : Easy S z) : Easy S (fun x => (Card.parse (survey G L (p x)).radix (z x)).total) :=
  (e.div (v u.radix)).div (v u.radix)
theorem base (e : Easy S t) : Easy S (fun x => (survey G L (p x)).base (t x)) := by
  have a : Easy S (fun x => ∑ i : Fin (G.width (p x)), G.load (p x) (t x) i.val false) :=
    (v u.width).collect fun h _ b => u.load (v.thenView h) (h e) b false
  exact (e.lt (v u.slots)).ite a (num _ 0)
theorem extraLoad (e : Easy S t) (a : Easy S i) :
    Easy S (fun x => (survey G L (p x)).extraLoad (t x) (i x)) :=
  (a.lt (v u.width)).ite ((u.load v e a true).sub (u.load v e a false)) (num _ 0)
theorem earn (e : Easy S t) (a : Easy S i) :
    Easy S (fun x => (survey G L (p x)).earn (t x) (i x)) := by
  have q := (u.live v e a).and (e.zero.or (u.live v (e.sub (num _ 1)) a).not)
  apply Easy.congr (((a.lt (v u.width)).and q).ite (u.profit v a) (num _ 0))
  intro x
  simp only [survey,Slab.atGrid,Slab.earn,Slab.opens]
  congr 1
theorem occupied (e : Easy S t) (a : Easy S i) (b : Easy S j) :
    Fast S (fun x => (survey G L (p x)).occupied (t x) (i x) (j x)) :=
  (b.le (v u.width)).and ((b.lt (v u.width)).imp ((a.lt (v u.cap)).and (u.live v e b)))
theorem follows (e : Easy S t) (a : Easy S i) (b : Easy S j) :
    Fast S (fun x => (survey G L (p x)).follows (t x) (i x) (j x)) :=
  ((a.lt (v u.width)).imp ((u.live v e.succ a).imp (a.eq b))).and
    ((b.lt (v u.width)).imp ((u.live v e b).imp (a.eq b)))
end Observe

end
end Twin.Pace
