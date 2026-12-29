import Twin.CapsuleGrid

namespace Twin.Capsule
open Finset Row

variable {v : ℕ} {x y : Bits v} {p q : Fin 3} {z : Bool}

theorem shift (s : Spec) (g : ∀ i,y i=true → x i=true) (t : z=true ∨ q=2) :
    advance z (grid s x p) (grid s y q) := by
  intro i
  have m : i.val+1 ≤ move z i := by unfold move;split <;> omega
  have e t : pre (grid s y q) t ≤ capacity s v :=
    (pre_le _ _).trans_eq (grid_sum _ _ _)
  by_cases h : i.val<2*v
  · apply le_trans _ (increasing (grid s x p) m)
    let k : Fin v := ⟨i.val/2,by omega⟩
    have a : i.val+1=2*(k.val+1) ∨ i.val+1=2*k.val+1 := by
      dsimp [k]
      omega
    rcases a with a|a
    · rw [a,grid_fixed s y q _ k.isLt,grid_fixed s x p _ k.isLt]
    rw [a,left_col,left_col,grid_fixed s y q _ k.isLt.le,grid_fixed s x p _ k.isLt.le]
    have u := g k
    simp only [grid,weight_side]
    cases b : x k <;> cases c : y k <;> first | exact le_rfl | (simp_all <;> omega)
  have b : i.val<2*v+3 := i.isLt
  rcases t with rfl|rfl
  · rw [pre_end _ (show Cols v ≤ move true i by
      have j : Cols v - 3 ≤ i.val := by unfold Cols;omega
      rw [move,if_pos ⟨rfl,j⟩]
      unfold Cols;omega),
      pre_all,grid_sum]
    exact e _
  apply le_trans _ (increasing (grid s x p) m)
  have a : i.val+1=2*v+1 ∨ i.val+1=2*v+2 ∨ i.val+1=Cols v := by unfold Cols;omega
  rcases a with a|a|a
  · rw [a,tail0,tail0,grid_fixed s y _ _ le_rfl,grid_fixed s x _ _ le_rfl]
    simp only [grid,weight_tag]
    split_ifs <;> omega
  · rw [a,tail1,tail1,tail0,tail0,grid_fixed s y _ _ le_rfl,grid_fixed s x _ _ le_rfl]
    simp only [grid,weight_tag]
    split_ifs <;> omega
  rw [a,pre_all,pre_all,grid_sum,grid_sum]

end Twin.Capsule
