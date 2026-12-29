import Twin.BinaryScan

namespace Twin.Binary
open Finset Poly
section

def chunk (n : ℕ) (x : Data) :=
  ∑ j : Fin n,if flag x j.val then 2^j.val else 0

theorem chunk_step (n : ℕ) (b : Bool) (x : Data) :
    chunk (n+1) (b::x)=b.toNat+2*chunk n x := by
  rw [chunk,chunk,Fin.sum_univ_succ,mul_sum]
  congr 1
  · cases b <;> rfl
  apply sum_congr rfl
  intro j _
  simp only [Fin.val_succ,flag_tail]
  split
  · exact pow_succ' _ _
  simp

theorem shifted (x : Data) (n i : ℕ) :
    flag (x.drop n) i ↔ flag x (n+i) := by
  simp only [flag,List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem blocks (l : List ℕ) (n : ℕ) (x : Data) :
    numbers (n::l) x=chunk (n+1) x :: numbers l (x.drop (n+1)) := by
  rw [numbers,List.ofFn_succ,numbers]
  apply congrArg₂ List.cons
  · change (∑ j : Fin (n+1), if flag x (span (n::l) 0+j.val) then 2^j.val else 0) = _
    simp [span_zero,chunk]
  apply congrArg List.ofFn
  funext i
  change readAt (n::l) x (i.val+1)=_
  change (∑ j : Fin (cell l i.val+1), if flag x (span (n::l) (i.val+1)+j.val)
    then 2^j.val else 0) = readAt l (x.drop (n+1)) i.val
  simp only [readAt,span_cons,shifted,add_assoc]

end
end Twin.Binary
