import Twin.Route
import Mathlib.Algebra.BigOperators.Fin

/-! First build individual lanes of consecutive jobs, then number the
matrix of lanes explicitly. -/
namespace Twin.Calendar
open Finset Net

def chainJob (d i j u L t : ℕ) : Job := ⟨u+t*L,i,u+(t+1)*L,j,d⟩

def lane (d i j u L q : ℕ) : Net where
  Id := Fin q
  num := Number.fin q
  job t := chainJob d i j u L t.val

theorem time_inc {i j L : ℕ} (l : 0 < L) (h : i < j) : i * L < j * L :=
  Nat.mul_lt_mul_of_pos_right h l

variable {d i j u L q v t : ℕ}

theorem bounds_lane (a : 0 < L) (e : u+q*L=v) (x : (lane d i j u L q).Id) :
    u ≤ ((lane d i j u L q).job x).l ∧
    ((lane d i j u L q).job x).l < ((lane d i j u L q).job x).r ∧
    ((lane d i j u L q).job x).r ≤ v := by
  change u ≤ u+x.val*L ∧ u+x.val*L < u+(x.val+1)*L ∧ u+(x.val+1)*L ≤ v
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (time_inc a (Nat.lt_succ_self _)) _,
    (Nat.add_le_add_left (Nat.mul_le_mul_right L x.isLt) _).trans_eq e⟩

def useAll (N : Net) : N.Pick := fun _ => true
def none (N : Net) : N.Pick := fun _ => false

theorem lane_in (a : 0 < L) (b : 0 < q) (d i j u r : ℕ) :
    (lane d i j u L q).starts (useAll _) u r = if i ≤ r then d else 0 := by
  unfold starts eval
  erw [sum_eq_single (⟨0,b⟩ : Fin q)]
  · simp [useAll,lane,chainJob]
  · intro x _ ne
    have e : 0 < x.val := by
      by_contra! h
      exact ne (Fin.ext (Nat.eq_zero_of_le_zero h))
    have g := Nat.mul_pos e a
    simp [useAll,lane,chainJob,g.ne']
  · intro b'; exact (b' (mem_univ _)).elim

theorem lane_out (a : 0 < L) (b : 0 < q) (e : u+q*L=v) (d i j r : ℕ) :
    (lane d i j u L q).stops (useAll _) v r = if j ≤ r then d else 0 := by
  unfold stops eval
  erw [sum_eq_single (⟨q-1,by omega⟩ : Fin q)]
  · simp [useAll,lane,chainJob,Nat.sub_add_cancel b,e]
  · intro x _ ne
    have c : x.val ≠ q-1 := fun h => ne (Fin.ext h)
    have f := time_inc a (show x.val+1 < q by omega)
    have y : u+(x.val+1)*L ≠ v := by omega
    simp [useAll,lane,chainJob,y]
  · intro b'; exact (b' (mem_univ _)).elim

theorem lane_level (a : 0 < L) (e : u+q*L=v) (l : u ≤ t) (h : t < v) (d i j : ℕ) :
    (lane d i j u L q).level (useAll _) t = d := by
  let m := (t-u)/L
  have g : m < q := (Nat.div_lt_iff_lt_mul a).mpr (by omega)
  have w := Nat.div_mul_le_self (t-u) L
  have low : u+m*L ≤ t := by unfold m; omega
  have high : t < u+(m+1)*L := by
    have : (t-u)/L < m+1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul a).mp this
    omega
  unfold level eval
  erw [sum_eq_single (⟨m,g⟩ : Fin q)]
  · simp [useAll,lane,chainJob,low,high]
  · intro x _ ne
    have c : x.val ≠ m := fun h => ne (Fin.ext h)
    have f : ¬ (u+x.val*L ≤ t ∧ t < u+(x.val+1)*L) := by
      rcases lt_or_gt_of_ne c with k|k
      · have := Nat.mul_le_mul_right L (show x.val+1 ≤ m from k); omega
      have := Nat.mul_le_mul_right L (show m+1 ≤ x.val from k); omega
    simp only [useAll,lane,chainJob,↓reduceIte]
    exact if_neg f
  · intro b'; exact (b' (mem_univ _)).elim

theorem lane_bal (_a : 0 < L) (e : u+q*L=v) (l : u < t) (h : t < v)
    (d i j r : ℕ) (b : j ≤ i) :
    (lane d i j u L q).starts (useAll _) t r ≤ (lane d i j u L q).stops (useAll _) t r := by
  by_cases z : q = 0
  · rw [z,zero_mul,add_zero] at e
    omega
  have shift (x : ℕ) : (chainJob d i j u L (x+1)).l =
      (chainJob d i j u L x).r := rfl
  cases q with
  | zero => contradiction
  | succ q =>
    unfold starts stops eval
    change (∑ x : Fin (q+1), if (chainJob d i j u L x.val).l=t ∧ i ≤ r then d else 0) ≤
      ∑ x : Fin (q+1), if (chainJob d i j u L x.val).r=t ∧ j ≤ r then d else 0
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f:=fun x =>
      if (chainJob d i j u L x.val).r=t ∧ j ≤ r then d else 0)]
    rw [Fin.val_zero,if_neg (show ¬((chainJob d i j u L 0).l=t ∧ i ≤ r) by simp [chainJob,l.ne]),
      zero_add]
    apply le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro x _
    simp only [Fin.val_succ,Fin.val_castSucc,shift]
    split_ifs <;> omega

end Twin.Calendar
