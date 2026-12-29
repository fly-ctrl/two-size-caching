import Twin.PolyEdgeRank

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure Matrix (R : D → Env) {n : D → ℕ} (G : ∀ x, Graph (n x)) : Prop where
  size : Easy R n
  edge : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ i j : ∀ x, Fin (n (p x)), Easy V (fun x => (i x).val) →
    Easy V (fun x => (j x).val) → Fast V (fun x => G (p x) (i x) (j x)=true)

variable {n : D → ℕ} {G : ∀ x, Graph (n x)} {p : D' → D}
theorem Matrix.pull (a : Matrix R G) (h : View R S p) :
    Matrix S (n:= fun x => n (p x)) (fun x => G (p x)) :=
  ⟨h a.size,fun {_ _ _} w => a.edge (h.thenView w)⟩

theorem Matrix.link (a : Matrix R G) {i j : ∀ x, Fin (n x)}
    (b : Easy R (fun x => (i x).val)) (d : Easy R (fun x => (j x).val)) :
    Fast R (fun x => i x<j x ∧ G x (i x) (j x)=true) :=
  (b.lt d).and (a.edge (View.id R) i j b d)

theorem Matrix.card (a : Matrix R G) : Easy R (fun x => (G x).edges.card) := by
  simp only [Graph.edges,card_filter,Fintype.sum_prod_type]
  apply a.size.collect
  intro T V q h i u
  apply (h a.size).collect
  intro T' V' q' h' j v
  exact ((a.pull (h.thenView h')).link (i:=fun x => i (q' x)) (j:=j) (h' u) v).bit

theorem Matrix.rank (a : Matrix R G) {u v : ∀ x, Fin (n x)}
    (y : Easy R (fun x => (u x).val)) (z : Easy R (fun x => (v x).val)) :
    Easy R (fun x => earlier (G x) (u x) (v x)) := by
  simp only [earlier,Graph.edges,filter_filter,card_filter,Fintype.sum_prod_type]
  apply a.size.collect
  intro T V q h i e
  apply (h a.size).collect
  intro T' V' q' h' j k
  have r := h.thenView h'
  have b := (a.pull r).link (i:=fun x => i (q' x)) (j:=j) (h' e) k
  exact (b.and ((((h' e).mul (r a.size)).add k).lt (r ((y.mul a.size).add z)))).bit

theorem Matrix.agenda (a : Matrix R G) {t : D → ℕ} {w : ∀ x, Fin (n x)}
    (d : Easy R t) (b : Easy R (fun x => (w x).val)) :
    Fast R (fun x => AtEdge (G x) (t x) (w x)) := by
  unfold AtEdge
  apply a.size.any
  intro T V q h i e
  apply (h a.size).any
  intro T' V' q' h' j k
  have r := h.thenView h'
  have u := (a.pull r).link (i:=fun x => i (q' x)) (j:=j) (h' e) k
  have l := (a.pull r).rank (u:=fun x => i (q' x)) (v:=j) (h' e) k
  have g := ((r b).eq (h' e)).or ((r b).eq k)
  exact (u.and ((l.succ.eq (r d)).and g)).congr fun x => by
    simp only [Fin.ext_iff,and_assoc]

end
end Twin.Poly

