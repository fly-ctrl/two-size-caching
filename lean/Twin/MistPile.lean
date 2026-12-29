import Twin.MistOpt
import Mathlib.Algebra.BigOperators.Fin

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

def piece (d W i : ℕ) := min d (W-d*i)

theorem piece_sum (d W k : ℕ) :
    (∑ i : Fin k, piece d W i.val) = min W (d*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.mul_succ]
    unfold piece
    omega

theorem piece_exact {d W : ℕ} (h : d∣W) (i : ℕ) :
    piece d W i=0 ∨ piece d W i=d := by
  obtain ⟨k,rfl⟩ := h
  rcases le_or_gt k i with a|a
  · left
    have := Nat.mul_le_mul_left d a
    unfold piece
    omega
  right
  have b := Nat.mul_le_mul_left d (Nat.succ_le_of_lt a)
  rw [Nat.mul_succ] at b
  unfold piece
  omega

theorem one_piece {d W i j : ℕ} (a : piece d W i ≠ 0)
    (b : piece d W j ≠ d) : i≤j := by
  by_contra! lt
  have e := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at e
  unfold piece at a b
  omega

variable {n : ℕ} (B : Bundle n) (V : Row n)

def shares : B.net.Id → ℕ := fun i => piece (B.task i.1).d (V i.1) i.2.val
def allot : Vector B.net := units (shares B V)
def col (f : Vector B.net) (i : Fin n) := ∑ j : Fin (B.num i), f ⟨i,j⟩

structure Within : Prop where
  low : ∀ i, (B.task i).d ≤ V i
  high : ∀ i, V i ≤ (B.task i).d*B.num i

variable {B V}

theorem Within.col (p : Within B V) (i) : col B (allot B V) i = V i := by
  simp only [Mist.col,allot,shares,← Nat.cast_sum,piece_sum,min_eq_left (p.high i)]

theorem Within.screen (p : Within B V) : Screen (Copy.group B) (allot B V) := by
  refine ⟨fun i => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_left _ _)⟩,?_⟩
  intro i m
  let j : Copy.Ix B := ⟨i.1,⟨0,lt_of_le_of_lt (Nat.zero_le _) i.2.isLt⟩⟩
  have x : i.2.val≠0 := by
    intro r
    apply m
    change (piece (B.task i.1).d (V i.1) i.2.val:ℝ) = ((B.task i.1).d:ℝ)
    simp only [piece,r,mul_zero,tsub_zero,min_eq_left (p.low i.1)]
  refine ⟨decide_eq_false x,j,by simp [Copy.group,j],rfl,?_⟩
  change (piece (B.task i.1).d (V i.1) 0:ℝ) = ((B.task i.1).d:ℝ)
  simp only [piece,mul_zero,tsub_zero,min_eq_left (p.low i.1)]

end
end Twin.Mist
