import Twin.Basic

namespace Twin

abbrev Row (n : ℕ) := Fin n → ℕ

namespace Row
variable {n : ℕ}

def pre (V : Row n) (r : ℕ) := ∑ v, if v.val < r then V v else 0

@[simp] theorem pre_zero (V : Row n) : pre V 0 = 0 := by simp [pre]

@[simp] theorem pre_all (V : Row n) : pre V n = ∑ v, V v := by
  simp [pre]

theorem pre_end (V : Row n) {r : ℕ} (h : n ≤ r) : pre V r = pre V n := by
  have : ∀ v : Fin n, v.val < r := fun v => lt_of_lt_of_le v.isLt h
  simp [pre, this]

theorem pre_le (V : Row n) (r : ℕ) : pre V r ≤ ∑ i, V i := by
  unfold pre
  apply Finset.sum_le_sum
  intro v _
  split <;> omega

theorem pre_step (V : Row n) (i : Fin n) : pre V (i.val+1) = pre V i.val + V i := by
  calc
    pre V (i.val+1) = pre V i.val + ∑ j, if j = i then V j else 0 := by
      unfold pre
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · have : j.val ≠ i.val := fun a => h (Fin.ext a)
        split_ifs <;> omega
    _ = _ := by simp

theorem pre_ext {V W : Row n} (h : ∀ r, pre V r = pre W r) : V = W := by
  funext i
  have := h (i.val+1)
  rw [pre_step, pre_step, h i.val] at this
  omega

theorem pre_dvd {V : Row n} {b : ℕ} (h : ∀ v, b ∣ V v) (r : ℕ) : b ∣ pre V r := by
  apply Finset.dvd_sum
  intro v _
  split
  · exact h v
  · exact dvd_zero _

/-- Two multiples less than a single step apart cannot differ in this direction. -/
theorem round {x y a b : ℕ} (hx : b ∣ x) (hy : b ∣ y) (h : x ≤ y + a)
    (ha : a < b) : x ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  by_cases g : i ≤ j
  · exact Nat.mul_le_mul_left b g
  have w := Nat.mul_le_mul_left b (show j+1 ≤ i by omega)
  rw [Nat.mul_add, Nat.mul_one] at w
  omega

def mark (s : Spec) (S : Finset (Fin n)) : Row n :=
  fun v => if v ∈ S then s.L else 0

theorem mark_sum (s : Spec) (S : Finset (Fin n)) : ∑ v, mark s S v = S.card * s.L := by
  simp [mark]

structure State (s : Spec) (C : ℕ) (V : Row n) : Prop where
  total : ∑ v, V v = C
  cap : ∀ v, V v ≤ s.L
  step : ∀ v, s.b ∣ V v

variable {s : Spec} {C : ℕ} {V W : Row n}

theorem mark_state {S : Finset (Fin n)} (h : S.card * s.L = C) :
    State s C (mark s S) := by
  constructor
  · rw [mark_sum, h]
  · intro v
    unfold mark
    split <;> simp
  · intro v
    unfold mark
    split
    · exact Nat.dvd_lcm_right _ _
    · exact dvd_zero _

theorem State.decode {k : ℕ} (a : State s (k*s.L) V) (dv : ∀ v, s.a ∣ V v) :
    ∃ S : Finset (Fin n), S.card = k ∧ V = mark s S := by
  let S := Finset.univ.filter fun v => V v ≠ 0
  have e : V = mark s S := by
    funext v
    by_cases h : V v = 0
    · simp [mark, S, h]
    have hd : s.L ∣ V v := Nat.lcm_dvd (dv v) (a.step v)
    have ev : V v = s.L := le_antisymm (a.cap v) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
    simpa [mark, S, h] using ev
  refine ⟨S, ?_, e⟩
  have h := a.total
  rw [e, mark_sum] at h
  exact Nat.eq_of_mul_eq_mul_right s.L_pos h

def below (V W : Row n) : Prop := ∀ r, pre W r ≤ pre V r

theorem below.trans {U : Row n} (h : below V W) (g : below W U) : below V U :=
  fun r => (g r).trans (h r)

theorem below.antisymm (h : below V W) (g : below W V) : V = W :=
  pre_ext fun r => le_antisymm (g r) (h r)

theorem below.refl (V : Row n) : below V V := fun _ => le_rfl

def potential (V : Row n) := ∑ r ∈ Finset.range n, pre V r

theorem State.bound (a : State s C V) : potential V ≤ n*C := by
  calc
    _ ≤ ∑ _r ∈ Finset.range n, C :=
      Finset.sum_le_sum fun r _ => (pre_le V r).trans_eq a.total
    _ = _ := by simp

theorem below.mono (h : below V W) : potential W ≤ potential V :=
  Finset.sum_le_sum fun r _ => h r

theorem below.flat (h : below V W) (a : State s C V) (b : State s C W)
    (eq : potential W = potential V) : V = W := by
  apply pre_ext
  intro r
  by_cases lt : r < n
  · apply Eq.symm
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.range n)
      (fun i _ => h i)).mp eq r (Finset.mem_range.mpr lt)
  rw [pre_end V (by omega : n ≤ r), pre_end W (by omega : n ≤ r), pre_all, pre_all,
    a.total, b.total]

theorem State.quantum (a : State s C V) : s.b ∣ potential V :=
  Finset.dvd_sum fun r _ => pre_dvd a.step r

end Row
end Twin
