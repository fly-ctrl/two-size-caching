import Twin.RaysTurn

namespace Twin.Rays
open Finset Capsule Row

section
variable {C r t R S P Q E D : ℕ}

theorem diff (a : t∣C) (b : t∣Q) (l : P+Q+E=C+C) (v : P≤C) :
    (C-P)%t=E%t := by
  have g : E+Q=C-P+C := by omega
  have f := congrArg (fun z => z%t) g
  rw [Nat.add_mod E,Nat.add_mod (C-P),Nat.mod_eq_zero_of_dvd a,
    Nat.mod_eq_zero_of_dvd b] at f
  simpa using f.symm

theorem price_eq (b : S<R) (l : P+Q+E=C+C) (v : P≤C)
    (c : R*P+S*Q+D=(R+S)*C) :
    D=(R-S)*(C-P)+S*E := by
  have h : R-S+S=R := Nat.sub_add_cancel b.le
  have f : (C-P)+P=C := Nat.sub_add_cancel v
  calc
    D = (R-S+S)*C + S*C - (R*P+S*Q) := by rw [h,← add_mul,← c];omega
    _ = (R-S)*(C-P)+S*E := by
      apply Nat.sub_eq_of_eq_add
      have u := congrArg (S * ·) l
      have w := congrArg ((R-S) * ·) f
      have k := congrArg (· * P) h
      nlinarith only [u,w,k]

theorem local_bound (b : S<R) (p : 0<r) (q : Nat.Coprime r t)
    (a : r∣C) (k : t∣C) (m : r∣P) (j : t∣Q) (l : P+Q+E=C+C)
    (v : P≤C) (c : R*P+S*Q+D=(R+S)*C)
    (d : D<(R-S)*(r*t)) (e : D<t*S) (f : D<r*R)
    (rt : r≠t) :
    (D=0 ∨ R≤D) ∧ min r t + E + (C-P) < r*t := by
  rcases sparse p b q (Nat.dvd_sub a m) (diff k j l v)
    (price_eq b l v c) d e f with h|h
  · have s : 0<t := Nat.pos_of_ne_zero (by
      intro l'
      simp [l'] at e)
    have v : 1<r ∨ 1<t := by omega
    have : min r t < r*t := by
      rcases v with r'|t'
      · exact lt_of_le_of_lt (min_le_right r t) (by nlinarith)
      exact lt_of_le_of_lt (min_le_left r t) (by nlinarith)
    omega
  omega

end

end Twin.Rays
