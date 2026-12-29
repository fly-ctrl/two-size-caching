import Twin.PolySplice

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure Script (R : D → Env) {n : D → ℕ} (A : ∀ x, Tests (n x)) : Prop where
  len : Easy R (fun x => (A x).length)
  get : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ i : ∀ x, Fin (A (q x)).length, Easy V (fun x => (i x).val) →
      Mask V (n:= fun x => n (q x)) (fun x => (A (q x)).get (i x))

variable (s : Spec) {n t : D → ℕ} {p : D' → D} {A : ∀ x, Tests (n x)}

theorem Script.chunk (a : Script R A) (b : Easy R n) (d : Easy R t)
    (h : View R S p) {i : ∀ x, Fin (A (p x)).length} (e : Easy S (fun x => (i x).val)) :
    Reads S (fun x => Poly.chunk s (t (p x)) (A (p x)) (i x)) :=
  segment s (h b) ((h d).add (e.mul (num _ (duration s)))) (a.get h i e)

theorem Script.before (a : Script R A) (b : Easy R n) (d : Easy R t)
    (h : View R S p) {r : D' → ℕ} (e : Easy S r) :
    Easy S (fun x => Poly.before s (t (p x)) (A (p x)) (r x)) := by
  unfold Poly.before
  apply (h a.len).collect
  intro T V q w i k
  exact (k.lt (w e)).ite (a.chunk s b d (h.thenView w) k).count (num _ 0)

theorem Script.build (a : Script R A) (b : Easy R n) (d : Easy R t) :
    Reads R (fun x => Sequence.build s (t x) (A x)) := by
  intro T V p h f c
  simp only [tally_build]
  apply Easy.add
  · apply (h a.len).collect
    intro T' V' q w i k
    exact (a.chunk s b d (h.thenView w) k).sum
      ((c.pull w).shifted (a.before s b d (h.thenView w) k))
  exact (checkpoint s (h b) ((h d).add ((h a.len).mul (num _ (duration s))))).sum
    (c.shifted (a.before s b d h (h a.len)))

end
end Twin.Poly

