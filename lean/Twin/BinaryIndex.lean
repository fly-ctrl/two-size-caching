import Twin.BinaryColumns

namespace Twin.Binary
open Finset Poly Poly.Counter
section

theorem at_front (u : Data) {k j : ℕ} (h : j≤k) : ones (block k u) j=0 := by
  induction k generalizing j with
  | zero => rw [show j=0 by omega,ones_zero]
  | succ k ih =>
    cases j with
    | zero => rw [ones_zero]
    | succ j => rw [block_succ,ones_cons,ih (by omega)];rfl

theorem past (u : Data) (k j : ℕ) : ones (block k u) (k+1+j)=1+ones u j := by
  induction k with
  | zero => rw [block_zero,show 0+1+j=j+1 by omega,ones_cons];rfl
  | succ k ih =>
    rw [block_succ,show k+1+1+j=k+1+j+1 by omega,ones_cons,ih]
    simp

theorem locate (l : List ℕ) (i j : ℕ) (f : i<l.length) (p : j≤cell l i) :
    span l i+j < (pack l).length ∧ ones (pack l) (span l i+j)=i := by
  induction l generalizing i with
  | nil => simp at f
  | cons a l u =>
    rw [pack]
    have c : (block a (pack l)).length=a+1+(pack l).length := by
      simp only [block,List.length_append,List.length_replicate,List.length_cons]
      omega
    rw [c]
    cases i with
    | zero =>
      change j≤a at p
      rw [span_zero,zero_add]
      exact ⟨by omega,at_front _ p⟩
    | succ i =>
      rw [List.length_cons] at f
      change j≤cell l i at p
      obtain ⟨r,t⟩ := u i (by omega) p
      rw [span_cons,add_assoc,past,t]
      exact ⟨by omega,by omega⟩

theorem rangeSize (l : List ℕ) (i : ℕ) :
    cell (lengths l) i=(cell l i).log2 := by
  by_cases h : i<l.length
  · simp [cell,lengths,List.getD_eq_getElem?_getD,h]
  rw [cell_out _ _ (by simpa [lengths] using le_of_not_gt h),cell_out _ _ (le_of_not_gt h)]
  rfl

theorem digit (l : List ℕ) (i j : ℕ) (f : i<l.length) (p : j≤cell (lengths l) i) :
    flag (digits l) (span (lengths l) i+j) ↔ (cell l i).testBit j=true := by
  obtain ⟨g,e⟩ := locate _ i j (by simpa [lengths] using f) p
  simp [flag,digits,List.getD_eq_getElem?_getD,g,e]

end
end Twin.Binary
