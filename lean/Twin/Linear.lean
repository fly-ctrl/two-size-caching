import Twin.Tracks
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
The interval LP in occupied units. At an optimum, a coordinate y earns
y * fee(d) / d. Vertex means that no distinct feasible points have the
specified vector as their midpoint.
-/
namespace Twin
noncomputable section
namespace Line
variable {I : Type} [Fintype I] (L : Line I)

def box (f : I → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ (L.size i : ℝ)
def cut (f : I → ℝ) (t : ℕ) := ∑ i, if L.active t i then f i else 0
def LP (C : ℕ) (f : I → ℝ) := L.box f ∧ ∀ t, L.cut f t ≤ C
def profit (s : Spec) (f : I → ℝ) :=
  ∑ i, f i * (s.fee (L.size i) : ℝ) / (L.size i : ℝ)

def Vertex (P : (I → ℝ) → Prop) (f : I → ℝ) :=
  P f ∧ ∀ g h, P g → P h → (∀ i, g i + h i = f i + f i) → g = f

def opt (s : Spec) (P : (I → ℝ) → Prop) (Z : ℕ) (f : I → ℝ) :=
  Vertex P f ∧ L.profit s f = Z ∧ ∀ g, P g → L.profit s g ≤ Z

def units (p : I → Bool) (i : I) : ℝ := if p i then L.size i else 0

theorem binary {C : ℕ} (p : I → Bool) : L.LP C (L.units p) ↔ L.Fits p C := by
  have box' : L.box (L.units p) := by
    intro i
    unfold units
    split <;> simp
  have eq (u : ℕ) : L.cut (L.units p) u = (L.useAt p u : ℝ) := by
    rw [cut, useAt, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : p i = true <;> by_cases a : L.active u i <;> simp [units, b, a]
  simp only [LP,box',true_and,eq,Nat.cast_le,Fits]

theorem Word.binary_profit {L : Line I} {s : Spec} (a : L.Word s) (p : I → Bool) :
    L.profit s (L.units p) = (L.value s p : ℝ) := by
  rw [profit, value, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have di : (0:ℝ) < L.size i := Nat.cast_pos.mpr (s.pos (a.sizes i))
  by_cases b : p i = true
  · simp only [units,b,if_true]
    rw [div_eq_iff di.ne', mul_comm]
  simp [units,b]

end Line

namespace Net
variable (N : Net) (f : N.Id → ℝ)

def amount (t r : ℕ) := ∑ i, if visible (N.job i) t r then f i else 0
def across (t : ℕ) :=
  ∑ i, if (N.job i).l ≤ t ∧ t < (N.job i).r then f i else 0

variable {N f} {s : Spec} {w T C : ℕ}

theorem Good.lp (a : N.Good s w 0 T) :
    (N.splitLine w).LP C f ↔ (N.splitLine w).box f ∧
    ∀ t r, N.amount f t r ≤ (C:ℝ) := by
  unfold Line.LP
  apply and_congr_right
  intro b
  exact (a.split_weights (C:=(C:ℝ)) f (fun i => (b i).1) (by positivity)).symm

theorem Good.last_amount (a : N.Good s w 0 T) (t : ℕ) :
    N.amount f t w = N.across f t := by
  apply Finset.sum_congr rfl
  intro i _
  have h := a.cols i
  have e : visible (N.job i) t w ↔ (N.job i).l ≤ t ∧ t < (N.job i).r := by
    unfold visible
    omega
  simp [e]

theorem Good.lp_area (a : N.Good s w 0 T) (f : N.Id → ℝ) :
    (s.scale : ℝ) * (N.splitLine w).profit s f =
      ∑ t ∈ Finset.range T, N.across f t := by
  rw [Line.profit, Finset.mul_sum]
  unfold across
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : (Finset.range T).filter (fun t => (N.job i).l ≤ t ∧ t < (N.job i).r) =
      Finset.Ico (N.job i).l (N.job i).r := by
    ext t
    have := a.bounds i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, e, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, a.span i]
  have hd : (0:ℝ) < (N.job i).d := Nat.cast_pos.mpr (s.pos (a.sizes i))
  have h := congrArg (Nat.cast : ℕ → ℝ) (s.unit_price (a.sizes i))
  simp only [Nat.cast_mul] at h
  change (s.scale:ℝ) * (f i * (s.fee (N.job i).d : ℝ) / ((N.job i).d:ℝ)) = _
  rw [← mul_div_assoc, div_eq_iff hd.ne']
  calc
    _ = f i * ((s.scale:ℝ) * (s.fee (N.job i).d:ℝ)) := by ring
    _ = _ := by rw [h]; ring

theorem Good.lp_upper (a : N.Good s w 0 T) {Z : ℕ} (hz : s.scale * Z = T*C)
    (p : (N.splitLine w).LP C f) : (N.splitLine w).profit s f ≤ Z := by
  have bound := (a.lp.mp p).2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.scale from Nat.cast_pos.mpr s.scale_pos)
  rw [a.lp_area]
  calc
    _ ≤ ∑ _ ∈ Finset.range T, (C:ℝ) :=
      Finset.sum_le_sum fun t _ => (a.last_amount t) ▸ bound t w
    _ = _ := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hz.symm
      simpa using h

end Net
end
end Twin
