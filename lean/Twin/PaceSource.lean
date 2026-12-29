import Twin.PaceWrite

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Chain
variable {k v r : D → ℕ} {C : ∀ x, Chain (k x) (v x)}

def Source (R : D → Env) {k v : D → ℕ} (C : ∀ x, Chain (k x) (v x)) :=
  Easy R k ∧
  Values R (n:=v) (fun x => (C x).level) ∧
  Values R (n:=v) (fun x i => ((C x).color i).val) ∧
  Matrix R (n:=v) (fun x => (C x).edge)

theorem Source.count (h : Source R C) : Easy R k := h.1
theorem Source.level (h : Source R C) :
    Values R (n:=v) (fun x => (C x).level) := h.2.1
theorem Source.color (h : Source R C) :
    Values R (n:=v) (fun x i => ((C x).color i).val) := h.2.2.1
theorem Source.edges (h : Source R C) :
    Matrix R (n:=v) (fun x => (C x).edge) := h.2.2.2

theorem smaller {a b : D → ℕ} (u : Easy R a) (w : Easy R b) :
    Easy R (fun x => min (a x) (b x)) := by
  simpa only [min_def] using (u.le w).ite u w

theorem larger {a b : D → ℕ} (u : Easy R a) (w : Easy R b) :
    Easy R (fun x => max (a x) (b x)) := by
  simpa only [max_def] using (u.le w).ite w u

theorem fin_eq {i j : ∀ x, Fin (v x)} (u : Easy R (fun x => (i x).val))
    (w : Easy R (fun x => (j x).val)) : Fast R (fun x => i x=j x) :=
  (u.eq w).congr (fun _ => Fin.ext_iff.symm)

theorem existsBit {P : D → Bool → Prop} (h : ∀ b, Fast R (fun x => P x b)) :
    Fast R (fun x => ∃ b, P x b) :=
  ((h false).or (h true)).congr (fun _ => by simp [Bool.exists_bool])

theorem slot {P : ∀ x, Slot (k x) → Prop} (u : Easy R k)
    (h : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
      ∀ i : ∀ x, Fin (k (p x)), Easy V (fun x => (i x).val) → ∀ a b : Bool,
      Fast V (fun x => P (p x) ((i x,a),b))) :
    Fast R (fun x => ∃ i, P x i) := by
  simp only [Slot,Cell,Prod.exists]
  apply u.any
  intro T V q b i e
  exact existsBit (fun t => existsBit (h b i e t))

namespace Source
variable (c : Source R C)
include c

theorem pull {p : D' → D} (h : View R S p) :
    Source S (k:=fun x => k (p x)) (v:=fun x => v (p x)) (fun x => C (p x)) :=
  ⟨h c.count,fun {_ _ _} d => c.level (h.thenView d),
    fun {_ _ _} d => c.color (h.thenView d),c.edges.pull h⟩

theorem link {i j : ∀ x, Fin (v x)} (u : Easy R (fun x => (i x).val))
    (w : Easy R (fun x => (j x).val)) :
    Fast R (fun x => (C x).link (i x) (j x)=true) :=
  c.edges.edge (View.id R) (fun x => min (i x) (j x)) (fun x => max (i x) (j x))
    (smaller u w) (larger u w)

end Source

end
end Twin.Pace
