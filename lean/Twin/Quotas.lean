import Twin.Profile

namespace Twin.Gap

theorem bezout_room {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    ∃ i j : ℕ, a*i + b*j + 1 = a*b := by
  let x := -Nat.gcdA a b
  let y := -Nat.gcdB a b
  have neg : (a:ℤ)*x + b*y = -1 := by
    have e := Nat.gcd_eq_gcd_ab a b
    rw [h.gcd_eq_one,Nat.cast_one] at e
    unfold x y
    linarith
  let i := x % b
  let j := y + a * (x / b) + a
  have row : (a:ℤ)*i + b*j + 1 = a*b := by
    unfold i j
    linarith [congrArg (fun v : ℤ => v*a) (Int.emod_add_mul_ediv x b)]
  have ni : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have m : i < (b:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have e := mul_le_mul_of_nonneg_left (show i+1 ≤ (b:ℤ) by omega) (show 0 ≤ (a:ℤ) by omega)
  have nj : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (b:ℤ) by omega)
    linarith
  refine ⟨i.toNat,j.toNat,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg ni, Int.toNat_of_nonneg nj]
  exact row

def Can (s : Spec) (d : ℕ) : Prop := ∃ i j : ℕ, s.a*i + s.b*j = d

theorem small_two (s : Spec) : 2 ≤ s.m := by
  have g := s.a_mul_m
  have h := s.hab.trans_le s.b_le
  by_contra! w
  have e := Nat.mul_le_mul_left s.a (show s.m ≤ 1 by omega)
  omega

theorem quota (s : Spec) :
    ∃ E : ℕ, Can s E ∧ E + gapUnit s = s.L ∧ s.a ≤ E ∧ E < s.L := by
  have pos : 0 < gapUnit s := Nat.gcd_pos_of_pos_left _ s.ha
  let m := s.a / gapUnit s
  let n := s.b / gapUnit s
  have l : gapUnit s*m = s.a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have r : gapUnit s*n = s.b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd pos
  obtain ⟨i,j,g⟩ := bezout_room
    (show 0 < m from Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at l; exact s.ha.ne l))
    (show 0 < n from Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at r; exact s.hb.ne r)) cop
  have e : s.a*i+s.b*j+gapUnit s = s.L := by
    calc
      _ = gapUnit s*(m*i+n*j+1) := by rw [mul_add,mul_add,← mul_assoc,← mul_assoc,r,l,mul_one]
      _ = s.L := by rw [g,← cop.lcm_eq_mul,← Nat.lcm_mul_left,l,r]; rfl
  have b : s.a + s.a ≤ s.L := by
    have q := Nat.mul_le_mul_left s.a (small_two s)
    rwa [s.a_mul_m,mul_two] at q
  have k : gapUnit s ≤ s.a := Nat.le_of_dvd s.ha (Nat.gcd_dvd_left _ _)
  exact ⟨_,⟨i,j,rfl⟩,e,by omega,by omega⟩

theorem Can.add {s : Spec} {u v : ℕ} (x : Can s u) (y : Can s v) : Can s (u+v) := by
  obtain ⟨a,b,rfl⟩ := x
  obtain ⟨c,d,rfl⟩ := y
  exact ⟨a+c,b+d,by ring⟩

theorem room (s : Spec) (u : ℕ) (h : u = 0 ∨ s.size u) :
    ∃ a b : ℕ, u + (s.a*a+s.b*b) = s.L := by
  rcases h with rfl|h
  · exact ⟨s.m,0,by simp⟩
  rcases h with rfl|rfl
  · exact ⟨s.m-1,0,by have := s.a_short; omega⟩
  · refine ⟨0,s.h-1,?_⟩
    have g := s.b_mul_h
    rw [← Nat.sub_add_cancel (show 1 ≤ s.h from s.h_pos)] at g
    rw [mul_add,mul_one] at g
    simp only [mul_zero,zero_add]
    omega

theorem cover {s : Spec} {E : ℕ} (h : Can s E) (le : E ≤ s.L) :
    ∃ i j, E + (s.a*i+s.b*j) = 2*s.L := by
  obtain ⟨x,y,g⟩ := h
  have a : x ≤ s.m := Nat.le_of_mul_le_mul_left (by rw [s.a_mul_m]; omega) s.ha
  have b : y ≤ s.h := Nat.le_of_mul_le_mul_left (by rw [s.b_mul_h]; omega) s.hb
  refine ⟨s.m-x,s.h-y,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,s.a_mul_m,s.b_mul_h]
  omega

theorem provision (s : Spec) {I : Type} [Fintype I] (d : I → ℕ)
    (size : ∀ i, d i = 0 ∨ s.size (d i)) {E k : ℕ}
    (h : ∃ x y : ℕ, E + (s.a*x+s.b*y) = 2*s.L) (hk : Fintype.card I + 2 ≤ k) :
    ∃ a b : ℕ, (∑ i, d i) + (s.a*a+s.b*b) + E = k*s.L := by
  choose A B g using fun i => room s (d i) (size i)
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => g i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
  obtain ⟨l,r,w⟩ := h
  let a := (∑ i, A i) + (k-Fintype.card I-2)*s.m
  have p : (∑ i, d i) + (s.a*a+s.b*(∑ i, B i)) + 2*s.L = k*s.L := by
    unfold a
    rw [mul_add,mul_left_comm s.a,s.a_mul_m]
    have f : Fintype.card I*s.L + (k-Fintype.card I-2)*s.L + 2*s.L = k*s.L := by
      rw [← add_mul,← add_mul, show Fintype.card I + (k-Fintype.card I-2)+2 = k by omega]
    omega
  exact ⟨a+l,(∑ i, B i)+r,by rw [mul_add s.a a l,mul_add s.b _ r]; omega⟩

end Twin.Gap
