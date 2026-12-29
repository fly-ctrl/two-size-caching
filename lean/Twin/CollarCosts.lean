import Twin.CollarTable

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

variable {n : D → ℕ} {G : ∀ x, Graph (n x)} {f : D → Feature}
  (k : ℕ) (a : Matrix R G)

theorem paint (b : Easy R n) (q : Expr R f) :
    Easy R (fun x => ∑ i : Fin (n x),∑ j : Slot k,seat k (f x) i j) := by
  apply b.collect
  intro T V p r i h
  apply (num V (k+2)).collect
  intro T' V' p' r' j g
  have v := r.thenView r'
  have u := r' h
  have x := u.mul (num _ (Clock.gap k))
  exact q v (easy_id k (v b) u g)
    (x.add ((g.eq (num _ (k+1))).ite (num _ (k+2)) g))
    (x.add (g.zero.ite (num _ (k+3)) ((num _ (k+4)).add g)))

include a
theorem width : Easy R (fun x => Fintype.card (Id (G x) k)) := by
  simp only [cards]
  exact (a.size.mul (num _ _)).add ((num _ 2).mul a.card)

theorem join_edges (q : Expr R f) : Easy R (fun x => ∑ e∈(G x).edges,
    (wireAt (G x) k (f x) e true + wireAt (G x) k (f x) e false)) := by
  simp only [Graph.edges,sum_filter,Fintype.sum_prod_type]
  apply a.size.collect
  intro T V p r i h
  apply (r a.size).collect
  intro T' V' p' r' j u
  have v := r.thenView r'
  let z := fun x => i (p' x)
  have l := (a.pull v).link (i:=z) (j:=j) (r' h) u
  have t := (a.pull v).rank (u:=z) (v:=j) (r' h) u
  have g (b : Bool) : Easy V' (fun x => wireAt (G (p (p' x))) k
      (f (p (p' x))) (z x,j x) b) :=
    q v (((v a.size).mul (num _ (k+2))).add
      (((num _ 2).mul t).add (num _ (if b then 1 else 0))))
      (((r' h).mul (num _ (Clock.gap k))).add (num _ (hole k false)))
      ((u.mul (num _ (Clock.gap k))).add (num _ (hole k b)))
  exact l.ite ((g true).add (g false)) (num _ 0)

theorem simple (q : Expr R f) : Easy R (fun x => places (G x) k (f x)) := by
  simp only [places_sum]
  exact (paint k a.size q).add (join_edges k a q)

end Print

end Twin.Collar
