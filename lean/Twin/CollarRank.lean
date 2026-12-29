import Twin.CollarCosts

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

variable {n : D → ℕ} {G : ∀ x, Graph (n x)} {f : D → Feature}
  (k : ℕ) (a : Matrix R G)

def tickRank {n : ℕ} (G : Graph n) (k : ℕ) (u t : ℕ) (b : Bool) :=
  let m := Fintype.card (Id G k)*2
  let y := t*m + (2*u + if b then 1 else 0)
  places G k (fun x l r =>
    (if r*m+(2*x+1)<y then 1 else 0)+
    if l*m+(2*x+0)<y then 1 else 0)

theorem rank_eq {n : ℕ} (G : Graph n) (i : Id G k) (b : Bool) :
    (trace G k).line.atTime (i,b) =
      tickRank G k ((indices G k).code i) (key G k (i,b)) b := by
  unfold tickRank
  have l := rank_at G k i b
  simp only [explain,Fintype.card_prod,Fintype.card_bool] at l ⊢
  exact l

include a
theorem rank_value {u t : D → ℕ} (y : Easy R u) (z : Easy R t) (b : Bool) :
    Easy R (fun x => tickRank (G x) k (u x) (t x) b) := by
  have m := (width k a).mul (num _ 2)
  have h := (z.mul m).add (((num _ 2).mul y).add (num _ (if b then 1 else 0)))
  unfold tickRank
  apply simple k a
  intro T V p r i l g x e d
  have w (t : T → ℕ) (f : Easy V t) (c : ℕ) :=
    ((f.mul (r m)).add (((num _ 2).mul x).add (num _ c))).lt (r h)
  exact (w g d 1).bit.add (w l e 0).bit

def display {n : ℕ} (G : Graph n) (k : ℕ) (f : Feature) :=
  ∑ i,f ((indices G k).code i) ((trace G k).line.l i) ((trace G k).line.r i)

theorem shown (q : Expr R f) : Easy R (fun x => display (G x) k (f x)) := by
  simp only [display,Poly.unL,Poly.unR,rank_eq]
  apply simple k a (f:=fun x i l r => f x i
    (tickRank (G x) k i l false) (tickRank (G x) k i r true))
  intro T V p r i l u z e h
  exact q r z (rank_value k (a.pull r) z e false) (rank_value k (a.pull r) z h true)

end Print

end Twin.Collar
