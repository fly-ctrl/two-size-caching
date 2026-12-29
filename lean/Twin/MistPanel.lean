import Twin.MistDeduct

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable (s : Spec) (v : ℕ)

def middle : Panel v := fun i =>
  if i.val<2*v then (if i.val%2=0 then s.L+s.a else 2*s.L-s.a)
  else (if i.val=2*v then 2*s.L else s.L)

variable {v}

theorem first_side (i : Fin v) : middle s v (side i false)=s.L+s.a := by
  simp only [middle,side,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

theorem second_side (i : Fin v) : middle s v (side i true)=2*s.L-s.a := by
  simp only [middle,side,↓reduceIte]
  split_ifs <;> omega

theorem thirds (j : Fin 3) :
    middle s v (tag v j)=(if j=0 then 2 else 1)*s.L := by
  simp only [tag,middle]
  split_ifs <;> simp_all

theorem middle_fixed : fixed s (middle s v) := by
  intro k h
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin v := ⟨k,h⟩
    change pre _ (2*(i.val+1))=_
    rw [pair_sum,first_side,second_side]
    change pre _ (2*k)+_+_=_
    rw [ih (by omega),mul_add, mul_one,add_mul]
    have := s.a_le
    omega

variable (v)

theorem middle_sum : (∑ i,middle s v i)=capacity s v := by
  rw [← pre_all,tail2,tail1,tail0,thirds,thirds,thirds,middle_fixed s v le_rfl,capacity]
  simp
  ring

theorem profile : Profile s (capacity s v) (middle s v) := by
  have e := Mix.room s
  have d : s.a∣s.L := Nat.dvd_lcm_left _ _
  have b : s.b∣s.L := Nat.dvd_lcm_right _ _
  refine ⟨middle_sum s v,?_,?_,?_,?_,?_⟩
  · intro i
    unfold middle
    split_ifs <;> omega
  · intro i
    unfold middle
    split_ifs <;> omega
  · intro i g
    rw [middle,if_pos g]
    split <;> omega
  · intro i g
    rw [middle,if_neg g.not_gt]
    split
    · exact dvd_mul_of_dvd_right b _
    exact b
  intro i
  unfold middle
  split_ifs
  · exact dvd_add d (dvd_refl s.a)
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right d _) (dvd_refl s.a)
  · exact dvd_mul_of_dvd_right d _
  exact d

end
end Twin.Mist
