import Twin.PaceSource

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Chain
variable {k v r : D → ℕ} {C : ∀ x, Chain (k x) (v x)}

variable {i j : ∀ x, Fin (k x)} {y z : ∀ x, Fin (v x)} {t : D → ℕ}

theorem time (a : Easy R t) (d : Bool) : Easy R (fun x => bank (t x) d) := by
  have p := (a.mod (num _ 2)).eq (num _ 1)
  cases d with
  | true => simpa only [bank,parity,Bool.true_eq,decide_eq_true_eq] using p.ite a a.succ
  | false => simpa [bank,parity] using p.not.ite a a.succ

theorem place (s : Spec) (u : Easy R v) (b : Easy R r) (a : Easy R t)
    (h : Easy R (fun x => (i x).val)) (p : Easy R (fun x => (y x).val))
    (d f : Bool) : Easy R (fun x => (position s (r x) (t x) ((i x,d),f) (y x)).val) := by
  let e := (num R 2).mul h
  let j := ((num R 2).mul (e.add (num _ (if d then 1 else 0)))).add
    (num R (if f then 1 else 0))
  have w := larger u (num _ s.m)
  have m := j.mul (b.succ.mul w)
  have l := (smaller b (time a d)).mul w
  exact m.add (l.add ((test _ (f=true)).ite ((u.sub (num _ 1)).sub p) p))

namespace Source
variable (c : Source R C)
include c

theorem enabled (a : Easy R t) (h : Easy R (fun x => (i x).val))
    (p : Easy R (fun x => (y x).val)) (d : Bool) :
    Fast R (fun x => (C x).eligible (t x) (i x,d) (y x)) :=
  ((c.level (View.id R) y p).eq (time a d)).and
    (fin_eq (i:=fun x => (C x).color (y x)) (j:=i) (c.color (View.id R) y p) h)

theorem allow (a : Easy R t) (h : Easy R (fun x => (i x).val))
    (l : Easy R (fun x => (j x).val)) (p : Easy R (fun x => (y x).val))
    (q : Easy R (fun x => (z x).val)) (d f e g : Bool) :
    Fast R (fun x => (C x).allowed (t x) ((i x,d),f) (y x) ((j x,e),g) (z x)=true) := by
  have m : Fast R (fun x => (i x,d)=(j x,e)) :=
    ((fin_eq h l).and (test R (d=e))).congr fun _ => by simp
  exact ((c.enabled a h p d).and ((c.enabled a l q e).and
    (m.select (fin_eq p q) (c.link p q)))).congr fun _ => by simp [allowed]

end Source

end
end Twin.Pace
