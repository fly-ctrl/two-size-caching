import Twin.Stretch

/-! Residue sums for signed interval profiles. -/
namespace Twin.Gap
open Finset

def slice (p r T : ℕ) (f : ℕ → ℤ) :=
  ∑ t ∈ range T, if t % p = r then f t else 0

theorem slice_sum {p : ℕ} (hp : 0 < p) (T : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ range p, slice p r T f = ∑ t ∈ range T, f t := by
  unfold slice
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp [Nat.mod_lt t hp]

theorem clock_once (p r l : ℕ) (hr : r < p) (k : ℤ) :
    (∑ t ∈ Ico l (l+p), if t % p = r then k else 0) = k := by
  induction l with
  | zero =>
    simp only [zero_add,Nat.Ico_zero_eq_range]
    calc
      _ = ∑ t ∈ range p, if t = r then k else 0 := by
        apply sum_congr rfl
        intro t h
        rw [Nat.mod_eq_of_lt (mem_range.mp h)]
      _ = _ := by simp [hr]
  | succ l ih =>
    have a : insert (l+p) (Ico l (l+p)) = insert l (Ico (l+1) (l+1+p)) := by
      ext t
      simp only [mem_insert,mem_Ico]
      omega
    have h := congrArg (fun D : Finset ℕ => ∑ t ∈ D, if t % p = r then k else 0) a
    rw [sum_insert (by simp),sum_insert (by simp),Nat.add_mod_right,ih] at h
    exact (add_left_cancel h).symm

theorem clip (l p T : ℕ) (h : l+p ≤ T) (f : ℕ → ℤ) :
    (∑ t ∈ range T, if l ≤ t ∧ t < l+p then f t else 0) = ∑ t ∈ Ico l (l+p), f t := by
  have e : (range T).filter (fun t => l ≤ t ∧ t < l+p) = Ico l (l+p) := by
    ext t
    simp
    omega
  rw [← sum_filter,e]

theorem whole (l p r T : ℕ) (h : l+p ≤ T) (hr : r < p) (k : ℤ) :
    slice p r T (fun t => if l ≤ t ∧ t < l+p then k else 0) = k := by
  unfold slice
  calc
    _ = ∑ t ∈ range T, if l ≤ t ∧ t < l+p then (if t % p = r then k else 0) else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases g : t % p = r <;> simp [g]
    _ = _ := by rw [clip l p T h,clock_once _ _ _ hr]

theorem mod_lower {z : ℤ} (h : 0 ≤ z) (m : ℕ) : z % m ≤ z := by
  obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [← Int.natCast_emod]
  exact Int.ofNat_le.mpr (Nat.mod_le _ _)

variable {I : Type} [Fintype I] (s : Spec) (d start : I → ℕ) (w : I → ℤ)
def count (e : ℕ) := ∑ i, if d i = e then w i else 0
def bill := ∑ i, (s.fee (d i):ℤ)*w i

theorem total {T : ℕ} (sz : ∀ i, s.size (d i))
    (h : ∀ i, start i + s.time (d i) ≤ T) :
    ∑ t ∈ range T, profile s d start w t = (s.scale:ℤ)*bill s d w := by
  unfold profile bill
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [clip _ _ _ (h i),sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
  have e := congrArg (Nat.cast : ℕ → ℤ) (s.unit_price (sz i))
  simp only [Nat.cast_mul] at e
  rw [← mul_assoc (s.scale:ℤ),e]
  ring

theorem residue {T : ℕ} (h : ∀ i, start i + s.time (d i) ≤ T)
    {a b : ℕ} (sz : ∀ i, d i = a ∨ d i = b) {r : ℕ} (hr : r < s.time a) :
    ∃ j : ℤ, slice (s.time a) r T (profile s d start w) =
      (a:ℤ)*count d w a + b*j := by
  let part := fun (i : I) (k : ℤ) => slice (s.time a) r T
    (fun t => if start i ≤ t ∧ t < start i + s.time (d i) then k else 0)
  refine ⟨∑ i, if d i = a then 0 else part i (w i),?_⟩
  have swap : slice (s.time a) r T (profile s d start w) =
      ∑ i, part i (d i*w i) := by
    unfold part profile slice
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro t _
    split <;> simp_all only [sum_const_zero]
  rw [swap,count,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : d i = a
  · rw [if_pos e,if_pos e,mul_zero,add_zero,e]
    unfold part
    simp only [e]
    apply whole _ _ _ _ _ hr
    simpa [e] using h i
  · have q := (sz i).resolve_left e
    rw [if_neg e,if_neg e,mul_zero,zero_add,q]
    unfold part slice
    rw [mul_sum]
    apply sum_congr rfl
    intros
    split_ifs <;> simp

end Twin.Gap
