import Twin.CollarBinary

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

variable {n : ℕ} (G : Graph n) (k : ℕ)
def localId (n k t r : ℕ) :=
  ((univ : Finset (Fin n × Slot k)).filter
    (fun j => slotCode k j < t*(k+2)+r)).card

def globalId (e : Fin n × Fin n) (b : Bool) :=
  n*(k+2)+(2*earlier G e.1 e.2+if b then 1 else 0)

theorem label1 (i : Fin n) (u : Slot k) :
    (indices G k).code (.inl (i,u)) = localId n k i.val u.val := rfl

theorem entry (e : Arc G) :
    (univ.filter fun z : Arc G => Rank.pair z.val<Rank.pair e.val).card =
      earlier G e.val.1 e.val.2 := by
  unfold earlier
  rw [card_filter,card_filter]
  exact sum_coe_sort G.edges (fun z => if Rank.pair z<Rank.pair e.val then 1 else (0:ℕ))

theorem label2 (e : Arc G) (b : Bool) :
    (indices G k).code (.inr (e,b)) = globalId G k e.val b := by
  change Fintype.card (Fin n × Slot k) +
    (2*(univ.filter fun z : Arc G => Rank.pair z.val<Rank.pair e.val).card+
      (if b then 1 else 0))=_
  rw [entry,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem local_sum (n k t r : ℕ) :
    localId n k t r = ∑ i : Fin n, ∑ j : Slot k,
      if i.val*(k+2)+j.val<t*(k+2)+r then 1 else 0 := by
  rw [localId,card_filter,Fintype.sum_prod_type]
  rfl

variable {u r z : D → ℕ}
theorem easy_id (m : Easy R u) (a : Easy R r) (c : Easy R z) :
    Easy R (fun x => localId (u x) k (r x) (z x)) := by
  simp only [local_sum,Slot]
  apply m.collect
  intro T V p h i l
  apply (num V (k+2)).collect
  intro T' V' p' h' j e
  have v := h.thenView h'
  exact ((((h' l).mul (num _ _)).add e).lt (v ((a.mul (num _ _)).add c))).bit

end Print

end Twin.Collar
