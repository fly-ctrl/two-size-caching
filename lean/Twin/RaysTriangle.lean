import Twin.SeamSound

namespace Twin.Rays

section
variable {r t R S E M D : ℕ}

/-- At the two extremal directions of a fixed order. -/
theorem triangle
    (c : D=(R-S)*M+S*E) (e : D<t*S) (d : D<(R-S)*(r*t)) :
    M + r*E < r*t := by
  by_contra! z
  have m := Nat.mul_le_mul_left (R-S) z
  have s : S*E < (R-S)*(r*E) := by
    rw [Nat.mul_add] at m
    omega
  rw [← Nat.mul_assoc] at s
  have u : S < (R-S)*r := Nat.lt_of_mul_lt_mul_right s
  have l := Nat.mul_le_mul_left S z
  rw [Nat.mul_add,mul_left_comm S r E,mul_left_comm S r t] at l
  have n : S*M ≤ r*((R-S)*M) := by
    rw [mul_left_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ u.le
  have w := Nat.mul_lt_mul_of_pos_left e (show 0 < r by
    by_contra! h
    have : r=0 := by omega
    simp [this] at d)
  rw [Nat.mul_comm t S,c,Nat.mul_add] at w
  omega

theorem sparse (ar : 0<r) (b : S<R)
    (q : Nat.Coprime r t) (l : r∣M) (w : M%t=E%t)
    (c : D=(R-S)*M+S*E) (d : D<(R-S)*(r*t)) (e : D<t*S) (f : D<r*R) :
    (D=0 ∧ M=0 ∧ E=0) ∨
    (E<r ∧ E<t ∧ M+2*r≤r*t ∧ R≤D) := by
  have o := triangle c e d
  have j : E<t := by
    have : S*E<t*S := by omega
    rw [mul_comm] at this
    exact Nat.lt_of_mul_lt_mul_right this
  by_cases m : M=0
  · rw [m,Nat.zero_mod,Nat.mod_eq_of_lt j] at w
    simp [c,m,← w]
  have p : 0<M := Nat.pos_of_ne_zero m
  have z : 0<E := by
    by_contra! h
    have u : E=0 := by omega
    rw [u,Nat.zero_mod] at w
    have := Nat.le_of_dvd p (q.mul_dvd_of_dvd_of_dvd l (Nat.dvd_of_mod_eq_zero w))
    omega
  have k := Nat.le_of_dvd p l
  have i : (R-S)*r+S*E≤D := by
    rw [c]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ k) _
  have r' : (R-S)*r+S*r=r*R := by
    rw [← add_mul,Nat.sub_add_cancel b.le, mul_comm]
  have h : E<r := Nat.lt_of_mul_lt_mul_left (show S*E<S*r by omega)
  have y : M+2*r≤r*t := by
    obtain ⟨v,rfl⟩ := l
    rw [← mul_add] at o
    have := Nat.lt_of_mul_lt_mul_left o
    rw [mul_comm 2,← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have d1 := Nat.le_mul_of_pos_right (R-S) ar
  have d2 := Nat.le_mul_of_pos_right S z
  exact .inr ⟨h,j,y,by omega⟩

end
end Twin.Rays
