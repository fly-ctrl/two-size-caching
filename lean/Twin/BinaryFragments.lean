import Twin.BinaryLimited

namespace Twin.Binary
open Finset Poly
section

variable {D D' : Type} {R : D → Env} {S : D' → Env}
variable {a b : D → Data} {n : D → ℕ} {v : D → List ℕ}

theorem separate (u : Bits R a) (v : Bits R b) :
    Bits R (fun x => a x ++ b x) := by
  refine ⟨(u.len.add v.len).congr fun _ => List.length_append.symm,?_⟩
  intro T V p h i e
  have w := e.lt (h u.len)
  apply ((w.and (u.get h e)).or (w.not.and (v.get h (e.sub (h u.len))))).congr
  intro x
  by_cases q : i x < (a (p x)).length
  · simp [q,flag,List.getD_eq_getElem?_getD,List.getElem?_append_left q]
  simp [q,flag,List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_not_gt q)]

theorem half (u : Bits R a) : Easy R (fun x => (a x).length/2) := u.len.div (num _ 2)

theorem first (u : Bits R a) : Bits R (fun x => left (a x)) := by
  refine ⟨(min_term (half u) u.len).congr fun _ => List.length_take.symm,?_⟩
  intro T V p h i e
  apply ((e.lt (h (half u))).and (u.get h e)).congr
  intro x
  simp only [flag,left,List.getD_eq_getElem?_getD,List.getElem?_take]
  split <;> simp_all only [false_and,true_and,Option.getD_none,Bool.false_eq_true]

theorem second (u : Bits R a) : Bits R (fun x => right (a x)) := by
  refine ⟨(u.len.sub (half u)).congr fun _ => List.length_drop.symm,?_⟩
  intro T V p h i e
  exact (u.get h ((h (half u)).add e)).congr fun x => by
    simp only [flag,right,List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem valid_shape (u : Bits R a) : Fast R (fun x => shape (a x)) :=
  (u.len.mod (num _ 2)).zero.and ((first u).unpack.pack.equal (first u))

theorem widths (b : Flat R v) : Flat R (fun x => lengths (v x)) := by
  refine ⟨b.len.congr fun _ => by simp [lengths],?_⟩
  intro T V p h i e
  exact (log_term (b.get h e)).congr fun _ => (rangeSize _ _).symm

end
end Twin.Binary
