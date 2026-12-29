import Twin.PolyCPrintLoop

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

structure Model (R : D → Env) (S : D' → Env) (p : D' → D) : Prop where
  var : ∀ j, Easy S (fun x => (R (p x)).arg j)
  input : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D'⦄, View S V q →
    ∀ ⦃i : T → ℕ⦄, Easy V i → Easy V (fun x => (R (p (q x))).input (i x))

variable {p : D' → D}

theorem Model.layer (h : Model R S p) (n : D' → ℕ) :
    Model (fun a : D × ℕ => (R a.1).push a.2) (next S n)
      (fun x => (p x.1,x.2.val)) := by
  constructor
  · intro j
    cases j with
    | zero => exact index S n
    | succ j => exact (Poly.down S n) (h.var j)
  intro T V q w i b
  exact h.input ((Poly.down S n).thenView w) b

theorem Model.eval (h : Model R S p) (t : Term) :
    Easy S (fun x => t.val (R (p x))) := by
  induction t generalizing D D' with
  | lit n => exact Poly.num _ _
  | var i => exact h.var i
  | read t a => exact h.input (View.id S) (a h)
  | bin o a b e f => exact (e h).bin (f h) o
  | cond c a b d e f => exact (d h).zero.ite (e h) (f h)
  | loop n b d e =>
    simp only [Term.val]
    apply (d h).sum
    exact e (h.layer _)

theorem Model.easy (h : Model R S p) {f : D → ℕ} (e : Easy R f) :
    Easy S (fun x => f (p x)) := by
  obtain ⟨t,g⟩ := e
  exact (h.eval t).congr fun x => g _

theorem Model.fast (h : Model R S p) {P : D → Prop} (a : Fast R P) :
    Fast S (fun x => P (p x)) := by
  obtain ⟨t,g⟩ := a
  exact (h.eval t).zero.congr fun x => g _

theorem same_input {p : D → Data} (h : ∀ x, (R x).input=(tape (p x)).input) :
    View tape R p := by
  have a : Model tape R p := by
    refine ⟨fun _ => Poly.num _ 0,?_⟩
    intro T V q w i b
    exact b.read.congr fun t => by rw [w.input,h]
  exact ⟨h,fun _ e => a.easy e⟩

end Counter

end
end Twin.Poly

