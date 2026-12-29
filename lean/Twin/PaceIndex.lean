import Twin.PolyComplete
import Twin.Chained

namespace Twin.Pace
open Finset Poly
noncomputable section

open Series Reduction Sequence
variable {n k l r : ℕ} (s : Spec) (F : ℕ → Graph n)

def lens (k l : ℕ) (r : ℕ) := ∑ j : Fin r, trials s (F (l+j.val)) k

theorem length_blocks (k l r : ℕ) :
    (blocks s F k l r).length = lens s F k l r := by
  induction r generalizing l with
  | zero => simp [blocks,lens]
  | succ r ih =>
    rw [blocks,List.length_append,tests_len,ih,lens,lens,Fin.sum_univ_succ]
    simp [Nat.add_left_comm,Nat.add_comm]

theorem lens_zero : lens s F k l 0=0 := by simp [lens]

theorem lens_succ (i : ℕ) :
    lens s F k l (i+1) = (tests s (F l) k).length + lens s F k (l+1) i := by
  rw [←length_blocks,blocks,List.length_append,length_blocks]

theorem locate (w : Fin n) (i : Fin (blocks s F k l r).length) :
    w∈(blocks s F k l r).get i ↔
    ∃ u : Fin r, ∃ j : Fin (tests s (F (l+u.val)) k).length,
      i.val=lens s F k l u.val+j.val ∧ w∈(tests s (F (l+u.val)) k).get j := by
  induction r generalizing l with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [Fin.exists_fin_succ]
    simp only [Fin.val_zero,Nat.add_zero,lens_zero,zero_add,Fin.val_succ,lens_succ]
    simp only [blocks] at i ⊢
    let X := tests s (F l) k
    let Y := blocks s F k (l+1) r
    by_cases e : i.val<X.length
    · refine ⟨fun h => .inl ⟨⟨_,e⟩,rfl,?_⟩,?_⟩
      · rw [List.get_eq_getElem,List.getElem_append_left e] at h
        exact h
      rintro (⟨j,v,a⟩ | ⟨u,j,v,_⟩)
      · rw [List.get_eq_getElem,List.getElem_append_left e]
        simpa only [List.get_eq_getElem,v] using a
      exfalso
      change i.val=X.length+_+_ at v
      omega
    have a := i.isLt.trans_eq (List.length_append (as:=X) (bs:=Y))
    let j : Fin Y.length := ⟨i.val-X.length,by
      change i.val<X.length+Y.length at a
      omega⟩
    have g : (X++Y).get i=Y.get j := by
      rw [List.get_eq_getElem,List.getElem_append_right (le_of_not_gt e)]
      rfl
    change w∈(X++Y).get i ↔ _
    rw [g,ih]
    have same (m : ℕ) : F (l+(m+1))=F (l+1+m) := congrArg F (by omega)
    constructor
    · rintro ⟨h,f,v,b⟩
      refine Or.inr ⟨h,?_⟩
      rw [same]
      refine ⟨f,?_,b⟩
      change i.val-X.length=_ at v
      change i.val=X.length+_+_
      omega
    rintro (⟨h,v,_⟩|⟨h,wit⟩)
    · have := h.isLt
      change h.val<X.length at this
      omega
    rw [same] at wit
    obtain ⟨f,v,b⟩ := wit
    refine ⟨h,f,?_,b⟩
    change i.val=X.length+_+_ at v
    change i.val-X.length=_
    omega

end
end Twin.Pace
