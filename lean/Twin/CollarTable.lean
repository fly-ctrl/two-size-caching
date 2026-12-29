import Twin.CollarLabels

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

abbrev Feature := ℕ → ℕ → ℕ → ℕ

def Expr (R : D → Env) (f : D → Feature) :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃i l r : T → ℕ⦄, Easy V i → Easy V l → Easy V r →
      Easy V (fun x => f (p x) (i x) (l x) (r x))

variable {n : ℕ} (G : Graph n) (k : ℕ)

def places (f : Feature) :=
  ∑ i : Id G k,f ((indices G k).code i) (key G k (i,false)) (key G k (i,true))

def seat (k : ℕ) (f : Feature) (i : Fin n) (j : Slot k) :=
  f (localId n k i.val j.val) (mark k i.val (openAt j)) (mark k i.val (closeAt j))

def wireAt (f : Feature) (e : Fin n × Fin n) (b : Bool) :=
  f (globalId G k e b) (mark k e.1.val (hole k false)) (mark k e.2.val (hole k b))

theorem places_sum (f : Feature) :
    places G k f =
      (∑ i : Fin n,∑ j : Slot k,seat k f i j) +
      ∑ e∈G.edges,(wireAt G k f e true + wireAt G k f e false) := by
  rw [places,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [label1]
    rfl
  rw [← sum_coe_sort G.edges]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool,label2,label2]
  rfl

theorem explain {E : Type} [Fintype E] (g : E → ℕ) (d : Number E) (e) :
    Rank.key g d e=g e * Fintype.card E + d.code e := rfl

theorem rank_at (i : Id G k) (b : Bool) :
    Rank.pos (key G k) (indices G k).events (i,b) =
      places G k (fun x l r =>
        let y := Rank.key (key G k) (indices G k).events (i,b)
        (if r*(Fintype.card (Id G k)*2)+(2*x+1)<y then 1 else 0)+
        if l*(Fintype.card (Id G k)*2)+(2*x+0)<y then 1 else 0) := by
  rw [Rank.pos,card_filter,Fintype.sum_prod_type,places]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [explain,Fintype.card_prod,Fintype.card_bool]
  rfl

end Print

end Twin.Collar
