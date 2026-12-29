import Twin.CapsuleIndex

namespace Twin.Capsule
open Finset Row

variable {v : ℕ} (V : Panel v) (s : Spec) (x : Bits v) (p : Fin 3)

theorem left_col (i : Fin v) :
    pre V (2*i.val+1)=pre V (2*i.val)+V (side i false) :=
  pre_step V (side i false)

theorem right_col (i : Fin v) :
    pre V (2*(i.val+1))=pre V (2*i.val+1)+V (side i true) := by
  rw [show 2*(i.val+1)=2*i.val+1+1 by omega]
  exact pre_step V (side i true)

theorem pair_sum (i : Fin v) :
    pre V (2*(i.val+1))=pre V (2*i.val)+V (side i false)+V (side i true) := by
  rw [right_col,left_col]

theorem tail_col (j : Fin 3) :
    pre V (2*v+j.val+1)=pre V (2*v+j.val)+V (tag v j) := pre_step V (tag v j)

theorem tail0 :
    pre V (2*v+1)=pre V (2*v)+V (tag v 0) := tail_col V 0
theorem tail1 :
    pre V (2*v+2)=pre V (2*v+1)+V (tag v 1) := tail_col V 1
theorem tail2 :
    pre V (2*v+3)=pre V (2*v+2)+V (tag v 2) := tail_col V 2

def fixed (s : Spec) (V : Panel v) := ∀ i,i≤v → pre V (2*i)=3*i*s.L

theorem grid_fixed : fixed s (grid s x p) := by
  intro k h
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin v := ⟨k,h⟩
    change pre _ (2*(i.val+1))=_
    rw [pair_sum]
    have e : pre (grid s x p) (2*i.val)=3*k*s.L := ih (by omega)
    have g σ : grid s x p (side i σ)=(if x i=σ then 1 else 2)*s.L := by
      rw [grid,weight_side]
    rw [e,g,g]
    cases x i <;> simp <;> ring

theorem grid_sum : (∑ i,grid s x p i)=capacity s v := by
  have g j : grid s x p (tag v j)=(if j=p then 2 else 1)*s.L := by
    rw [grid,weight_tag]
  rw [← pre_all,tail2,tail1,tail0,g,g,g,grid_fixed s x p v le_rfl,capacity]
  have h : p=0 ∨ p=1 ∨ p=2 := by omega
  rcases h with rfl|rfl|rfl <;> simp <;> ring

theorem grid_ok : banded s (capacity s v) (grid s x p) := by
  refine ⟨grid_sum s x p,?_⟩
  intro i
  unfold grid weight
  split_ifs <;> simp

include s in
theorem weight_sum : (∑ i,weight x p i)=3*v+4 := by
  have h := grid_sum s x p
  unfold grid capacity at h
  rw [← sum_mul] at h
  exact Nat.eq_of_mul_eq_mul_right s.L_pos h

end Twin.Capsule
