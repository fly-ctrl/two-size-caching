import Twin.Potential

/-! Interval matrices with a box per column. Every sufficiently small
positive step respecting the active inequalities at a whole solution
remains feasible. Nonbinding rows need a common positive step size. -/
namespace Twin
structure Board (I : Type) (T : ℕ) where
  l : I → Fin (T+1)
  r : I → Fin (T+1)
  forward : ∀ i, l i ≤ r i
  d : I → ℕ
  c : ℕ → ℕ

namespace Board
noncomputable section
open Finset

variable {I : Type} [Fintype I] {T : ℕ}
variable (B : Board I T) (s : Spec) (P : I → Bool)

def onRow (t : ℕ) (i : I) := (B.l i).val ≤ t ∧ t < (B.r i).val
instance (t : ℕ) (i : I) : Decidable (B.onRow t i) := by unfold onRow; infer_instance
def total (x : I → ℝ) (t : ℕ) := ∑ i, if B.onRow t i then x i else 0
def box (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ (B.d i:ℝ)
def okay (x : I → ℝ) := B.box x ∧ ∀ t, B.total x t ≤ B.c t
def allOf (i : I) : ℝ := if P i then B.d i else 0
def gain (x : I → ℝ) := ∑ i, x i * (s.time (B.d i):ℝ)
def best := B.okay (B.allOf P) ∧ ∀ x, B.okay x → B.gain s x ≤ B.gain s (B.allOf P)
def tight (t : ℕ) := B.total (B.allOf P) t = B.c t
def sign (x : I → ℝ) := ∀ i, if P i then x i ≤ 0 else 0 ≤ x i

theorem linear (x y : I → ℝ) (a : ℝ) (t : ℕ) :
    B.total (fun i => x i + a*y i) t = B.total x t + a*B.total y t := by
  unfold total
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem gain_linear (x y : I → ℝ) (a : ℝ) :
    B.gain s (fun i => x i + a*y i) = B.gain s x + a*B.gain s y := by
  simp [gain,add_mul,mul_assoc,sum_add_distrib,mul_sum]

/-- Simultaneous perturbation of any finite family of inequalities.
A positive derivative is permitted precisely when the slack is positive. -/
theorem spare {J : Type} (A : Finset J) (d r : J → ℝ)
    (g : ∀ j, 0 ≤ r j) (h : ∀ j, r j=0 → d j ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, 0 ≤ z → z ≤ a → ∀ j ∈ A, z*d j ≤ r j := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨a,p,q⟩ := ih
    by_cases b : 0 < d j
    · have v : 0 < r j := lt_of_le_of_ne (g j) (fun x => b.not_ge (h j x.symm))
      refine ⟨min a (r j/d j),lt_min p (div_pos v b),?_⟩
      intro z l u i e
      rcases mem_insert.mp e with rfl | hi
      · exact (le_div_iff₀ b).mp (le_min_iff.mp u).2
      exact q z l (le_min_iff.mp u).1 i hi
    refine ⟨a,p,?_⟩
    intro z l u i e
    rcases mem_insert.mp e with rfl | hi
    · exact (mul_nonpos_of_nonneg_of_nonpos l (le_of_not_gt b)).trans (g _)
    exact q z l u i hi

theorem perturb {P : I → Bool} {x : I → ℝ} (sizes : ∀ i, 0 < B.d i)
    (v : B.okay (B.allOf P)) (u : sign P x) (a : ∀ t, B.tight P t → B.total x t ≤ 0) :
    ∃ z : ℝ, 0 < z ∧ B.okay (fun i => B.allOf P i + z*x i) := by
  obtain ⟨b,p,q⟩ := spare (univ : Finset I) (fun i => |x i|) (fun i => (B.d i:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun i h => False.elim ((Nat.cast_pos.mpr (sizes i)).ne' h))
  obtain ⟨c,r,w⟩ := spare (range T) (B.total x)
    (fun t => (B.c t:ℝ)-B.total (B.allOf P) t)
    (fun i => sub_nonneg.mpr (v.2 i)) (fun t h => a t (sub_eq_zero.mp h).symm)
  let z := min b c
  have l : 0 < z := lt_min p r
  refine ⟨z,l,?_,?_⟩
  · intro i
    have e := q z l.le (min_le_left _ _) i (mem_univ _)
    rw [← abs_of_pos l, ← abs_mul,abs_le] at e
    have f := u i
    simp only [allOf]
    split_ifs at * with h
    · have := mul_nonpos_of_nonneg_of_nonpos l.le f
      constructor <;> linarith
    have := mul_nonneg l.le f
    constructor <;> linarith
  intro t
  by_cases ht : t < T
  · have e := w z l.le (min_le_right _ _) _ (mem_range.mpr ht)
    rw [linear]
    linarith
  have e (i : I) : ¬B.onRow t i := by unfold onRow;have := (B.r i).isLt;omega
  simp [total,e]

theorem no_gain {s : Spec} {P : I → Bool}
    (sizes : ∀ i, 0 < B.d i) (a : B.best s P) (x : I → ℝ) (f : sign P x)
    (h : ∀ t, B.tight P t → B.total x t ≤ 0) : B.gain s x ≤ 0 := by
  obtain ⟨z,p,u⟩ := B.perturb sizes a.1 f h
  have d := a.2 _ u
  rw [gain_linear,add_le_iff_nonpos_right] at d
  exact nonpos_of_mul_nonpos_right d p

end
end Board
end Twin
