import Twin.Law
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD

/-!
Nonnegative integer table with prescribed residue constraints on its
margins. Entries are lengths of intersections of two partitions.
-/
namespace Twin.Gap
open Finset

def mark (p : ℕ) (r H : ℤ) (i : ℕ) : ℤ := if i < p then i*r else H

theorem mark_zero {p : ℕ} (hp : 0 < p) (r H : ℤ) : mark p r H 0 = 0 := by
  simp [mark,hp]

theorem mark_step {p i : ℕ} {r H : ℤ} (hr : 0 ≤ r) (h : p*r ≤ H) (hi : i < p) :
    0 ≤ mark p r H i ∧ mark p r H i ≤ mark p r H (i+1) ∧ mark p r H (i+1) ≤ H := by
  have e : (i+1:ℤ)*r ≤ p*r := mul_le_mul_of_nonneg_right (by omega) hr
  unfold mark
  rw [if_pos hi]
  split <;> push_cast <;> have : 0 ≤ (i:ℤ)*r := by positivity
  all_goals constructor <;> [assumption; constructor <;> linarith]

theorem mark_strict {p : ℕ} {r H : ℤ} (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < H)
    (h : p*r ≤ H) : mark p r H (p-1) < H := by
  rw [mark,if_pos (by omega),Nat.cast_sub hp,Nat.cast_one,sub_mul,one_mul]
  rcases hr.eq_or_lt with e|e
  · simpa [← e] using hs
  linarith

def cell (f g : ℕ → ℤ) (i j : ℕ) :=
  min (f (i+1)) (g (j+1)) - min (f i) (g (j+1)) -
    (min (f (i+1)) (g j) - min (f i) (g j))

theorem cell_flip (f g : ℕ → ℤ) (i j : ℕ) : cell f g i j = cell g f j i := by
  simp only [cell,min_comm]
  omega

theorem cells (f g : ℕ → ℤ) {p i : ℕ} (hz : g 0 = 0)
    (a : 0 ≤ f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ g p) :
    ∑ j ∈ range p, cell f g i j = f (i+1) - f i := by
  rw [show (fun j => cell f g i j) = (fun j =>
       (min (f (i+1)) (g (j+1)) - min (f i) (g (j+1))) -
       (min (f (i+1)) (g j) - min (f i) (g j))) by rfl]
  rw [sum_range_sub (fun j => min (f (i+1)) (g j) - min (f i) (g j))]
  omega

theorem margins {a b p q : ℕ} {u v H : ℤ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < H)
    (sz : H = p*(a:ℤ)*u + q*(b:ℤ)*v)
    (row : p * ((a*u)%b) ≤ H) (col : q * ((b*v)%a) ≤ H) :
    ∃ S : ℕ → ℕ → ℤ,
      (∀ i < p, ∀ j < q, 0 ≤ S i j) ∧ 0 < S (p-1) (q-1) ∧
      (∑ i ∈ range p, ∑ j ∈ range q, S i j) = H ∧
      (∀ i < p, ∃ r, ∑ j ∈ range q, S i j = a*u+b*r) ∧
      (∀ j < q, ∃ c, ∑ i ∈ range p, S i j = a*c+b*v) := by
  let f := mark p ((a*u)%b) H
  let g := mark q ((b*v)%a) H
  have f0 : f 0 = 0 := mark_zero hp _ _
  have g0 : g 0 = 0 := mark_zero hq _ _
  have fp : f p = H := by simp [f,mark]
  have gq : g q = H := by simp [g,mark]
  have r := Int.emod_nonneg (a*u) (by omega : (b:ℤ) ≠ 0)
  have c := Int.emod_nonneg (b*v) (by omega : (a:ℤ) ≠ 0)
  have hf (i) (h : i < p) : 0 ≤ f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ H :=
    mark_step r row h
  have hg (j) (h : j < q) : 0 ≤ g j ∧ g j ≤ g (j+1) ∧ g (j+1) ≤ H :=
    mark_step c col h
  refine ⟨cell f g,?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    have := hf i hi
    have := hg j hj
    unfold cell
    omega
  · have l : f (p-1) < H := mark_strict hp r hs row
    have k : g (q-1) < H := mark_strict hq c hs col
    rw [cell,Nat.sub_add_cancel hp,Nat.sub_add_cancel hq,fp,gq]
    omega
  · calc
      _ = ∑ i ∈ range p, (f (i+1)-f i) := by
        apply sum_congr rfl
        intro i h
        exact cells f g g0 (by rw [gq]; exact hf i (mem_range.mp h))
      _ = H := by rw [sum_range_sub,fp,f0,sub_zero]
  · intro i hi
    rw [cells f g g0 (by rw [gq]; exact hf i hi)]
    have z := Int.emod_add_mul_ediv (a*u) b
    by_cases e : i+1 < p
    · refine ⟨-(a*u/(b:ℤ)),?_⟩
      simp only [f,mark,if_pos hi,if_pos e,Nat.cast_add,Nat.cast_one]
      linarith
    · have w : i+1 = p := by omega
      refine ⟨q*v + i*(a*u/(b:ℤ)),?_⟩
      rw [w,fp]
      rw [← w,Nat.cast_add,Nat.cast_one] at sz
      simp only [f,mark,if_pos hi]
      linarith [congrArg (fun t : ℤ => (i:ℤ)*t) z]
  · intro j hj
    simp_rw [cell_flip f g]
    rw [cells g f f0 (by rw [fp]; exact hg j hj)]
    have z := Int.emod_add_mul_ediv (b*v) a
    by_cases e : j+1 < q
    · refine ⟨-(b*v/(a:ℤ)),?_⟩
      simp only [g,mark,if_pos hj,if_pos e,Nat.cast_add,Nat.cast_one]
      linarith
    · have w : j+1 = q := by omega
      refine ⟨p*u + j*(b*v/(a:ℤ)),?_⟩
      rw [w,gq]
      rw [← w,Nat.cast_add,Nat.cast_one] at sz
      simp only [g,mark,if_pos hj]
      linarith [congrArg (fun t : ℤ => (j:ℤ)*t) z]

end Twin.Gap
