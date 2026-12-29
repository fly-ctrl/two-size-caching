import Twin.CollarRank

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

variable {I : Type} [Fintype I] {s : Spec} {L : Line I}

def feeAt (t : ℕ) : Feature := fun x l r => if t=l ∨ t=r then x else 0

theorem answers (d : Number I) (w : L.Word s) (t : Fin w.input.len) :
    d.code (w.input.req t) = ∑ i, feeAt t.val (d.code i) (L.l i) (L.r i) := by
  symm
  rw [sum_eq_single (w.req t)]
  · exact if_pos ((w.twice _ _).mp rfl)
  · intro i _ h
    exact if_neg (fun e => h ((w.twice t i).mpr e).symm)
  simp

theorem concatenate (d : Number I) (t : ℕ) :
    (∑ i, feeAt t ((labels d).code i) ((wrap s L).l i) ((wrap s L).r i)) =
      (∑ i, feeAt t (d.code i) (Fintype.card I+L.l i) (Fintype.card I+L.r i)) +
        ∑ j : Big I, feeAt t (Fintype.card I+j.val) (0+j.val) (3*Fintype.card I+j.val) := by
  rw [Fintype.sum_sum_type]
  rfl

variable {n : D → ℕ} {G : ∀ x,Graph (n x)}
  (k : ℕ) (a : Matrix R G) (s : Spec) {z : D → ℕ} (t : Easy R z)
include a t
theorem letters : Easy R (fun x =>
    ∑ i, feeAt (z x) ((labels (indices (G x) k)).code i)
      ((line (G x) s k).l i) ((line (G x) s k).r i)) := by
  simp only [line,concatenate]
  have c := width k a
  refine Easy.add ?_ ?_
  · apply shown k a (f:=fun x i l r => feeAt (z x) i
      (Fintype.card (Id (G x) k)+l) (Fintype.card (Id (G x) k)+r))
    intro T V p u j l r h e v
    exact (((u t).eq ((u c).add e)).or ((u t).eq ((u c).add v))).ite h (num _ 0)
  apply c.collect
  intro T V p u j h
  exact (((u t).eq ((num _ 0).add h)).or
    ((u t).eq (((num _ 3).mul (u c)).add h))).ite ((u c).add h) (num _ 0)

end Print

end Twin.Collar
