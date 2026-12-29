import Twin.PolyReadback

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure Visible (R : D → Env) (G : Grid D) : Prop where
  legal : Fast R G.legal
  width : Easy R G.width
  slots : Easy R G.slots
  cap : Easy R G.cap
  target : Easy R G.target
  profit : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃i : T → ℕ⦄, Easy V i → Easy V (fun x => G.profit (p x) (i x))
  load : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t i : T → ℕ⦄, Easy V t → Easy V i → ∀ b, Easy V (fun x => G.load (p x) (t x) (i x) b)

namespace Visible
variable {G : Grid D} {p : D' → D} {t i : D' → ℕ}

theorem term (v : Visible R G) (h : View R S p) (a : Easy S t) (c : Easy S i) (b : Bool) :
    Easy S (fun x => G.term (p x) (t x) (i x) b) :=
  a.zero.ite ((test S (b=true)).ite (v.profit h c) (num _ 0))
    (v.load h (a.sub (num _ 1)) c b)

theorem len (v : Visible R G) : Easy R G.stride := v.width.succ
theorem count (v : Visible R G) : Easy R G.count := v.slots.succ.mul v.len
theorem bound (v : Visible R G) : Easy R G.bound := by
  unfold Grid.bound
  apply (num R 1).add
  apply v.slots.succ.collect
  intro T V p h i c
  apply (h v.width).collect
  intro T' V' q u j b
  exact (v.term (h.thenView u) (u c) b true).add (v.term (h.thenView u) (u c) b false)

theorem addr (v : Visible R G) (h : View R S p) (a : Easy S t) (c : Easy S i) (j : Fin 3) :
    Easy S (fun x => G.locations (p x) (t x) (i x) j) := by
  have u := (h v.width).add (c.add ((h v.len).mul a))
  exact (test S (j=0)).ite c ((test S (j=1)).ite u u.succ)

theorem query (v : Visible R G) (h : View R S p) (a : Easy S t) (c : Easy S i)
    {d : D' → Fin 3 → ℕ} (e : ∀ j, Easy S (fun x => d x j)) :
    Fast S (fun x => G.query (p x) (t x) (i x) (d x)) := by
  have z : Easy S (fun x => G.term (p x) (t x) (i x) (decide (d x 0=1))) :=
    (((e 0).eq (num _ 1)).ite (v.term h a c true) (v.term h a c false)).congr
      fun x => by by_cases b : d x 0=1 <;> simp [b]
  have last := (a.zero.imp ((h v.target).le (e 1))).and
    (a.zero.not.imp ((e 1).le (h v.cap)))
  have line := (c.lt (h v.width)).imp ((e 2).eq ((e 1).add z))
  exact (v.legal.pull h).and ((c.zero.imp (e 1).zero).and
    (line.and ((c.eq (h v.width)).imp last)))

theorem uniform (v : Visible R G) : Uniform R G.checker := by
  refine ⟨v.count,v.bound,?_,?_⟩
  · intro T V p h t e j
    exact v.addr h (e.div (h v.len)) (e.mod (h v.len)) j
  intro T V p h t e d c
  exact v.query h (e.div (h v.len)) (e.mod (h v.len)) (d:=d) c
end Visible

theorem member {G : Grid Data} {A : Language} (v : Visible tape G)
    (a : ∀ x, A x ↔ G.yes x) : LocalNP A :=
  ⟨3,G.checker,v.uniform,fun x => (a x).trans (G.exact_check x)⟩

end
end Twin.Poly

