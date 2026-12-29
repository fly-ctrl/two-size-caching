import Twin.CalendarSize

namespace Twin
noncomputable section
open Finset
namespace Line
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {C : ℕ} {f : I → ℝ}

theorem Word.temporary (a : L.Word s) (q : L.LP C f) :
    L.forcedLP (C+s.b) f := by
  classical
  refine ⟨q.1,fun e => ?_⟩
  rw [Nat.cast_add]
  have b : L.cut f (L.atTime e) + (∑ i, if i=e.1 then (L.size i:ℝ) else 0) ≤
      (C:ℝ)+s.b := by
    simpa using add_le_add (q.2 (L.atTime e)) (Nat.cast_le.mpr (s.small (a.sizes e.1)) :
      (L.size e.1:ℝ) ≤ s.b)
  apply le_trans _ b
  rw [cut, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : i=e.1
  · subst i
    simp only [if_true,le_add_iff_nonneg_left]
    split
    · exact (q.1 _).1
    exact le_rfl
  simp [h]

end Line

namespace Calendar
open Net

variable {K N : Net} {s : Spec} {n T w C t r : ℕ}

theorem pass_start (a : K.Good s w 0 T) (i : K.Id) (b : (K.job i).l=t) (c : (K.job i).i=r+1)
    (unique : ∀ j, (K.job j).j ≠ r+1 ∨ (K.job j).r ≠ t) {j : K.Id}
    (p : visible (K.job j) t r) :
    (K.splitLine w).active ((K.splitLine w).l i) j := by
  have h₁ : (K.splitLine w).l j < (K.splitLine w).l i := by
    apply Rank.lt (K.tag w) K.num.events
    simp only [tag,Bool.false_eq_true,↓reduceIte]
    obtain d|⟨d,f⟩ := p.1
    · have := Rank.radix (b:=(K.job i).i) d (Nat.lt_succ_of_le (a.cols j).1)
      rw [Nat.succ_eq_add_one] at this
      rw [b]; omega
    rw [b,d,c]; omega
  exact ⟨h₁.le,(a.ordered.cross i j).mpr (by have := unique j;have := p.2;omega)⟩

theorem pass_end (a : K.Good s w 0 T) (i : K.Id) (b : (K.job i).r=t) (c : (K.job i).j=r+1)
    (unique : ∀ j, (K.job j).j = r+1 → (K.job j).r=t → j=i) {j : K.Id} (e : j ≠ i)
    (h : visible (K.job j) t r) : (K.splitLine w).active ((K.splitLine w).r i) j := by
  have h₁ := (a.ordered.cross j i).mpr (by have := h.1;omega)
  refine ⟨h₁.le,?_⟩
  apply Rank.lt (K.tag w) K.num.events
  simp only [tag,↓reduceIte]
  obtain d|⟨d,f⟩ := h.2
  · have := Rank.radix (b:=(K.job j).j) (show (K.job i).r < (K.job j).r by omega)
      (Nat.lt_succ_of_le (a.cols i).2)
    rw [Nat.succ_eq_add_one] at this
    omega
  have m : (K.job j).j ≠ r+1 := fun k => e (unique j k d)
  rw [b,d,c]; omega

variable {f : K.Id → ℝ} (a : K.Good s w 0 T)
    (q : (K.splitLine w).forcedLP (C+s.b) f)
include a q

theorem amount_start (i : K.Id) (b : (K.job i).l=t) (c : (K.job i).i=r+1)
    (d : (K.job i).d=s.b)
    (unique : ∀ j, (K.job j).j ≠ r+1 ∨ (K.job j).r ≠ t) : K.amount f t r ≤ C := by
  classical
  have h := q.2 (i,false)
  rw [Nat.cast_add] at h
  apply le_of_add_le_add_right
  apply le_trans _ h
  have y : (s.b:ℝ) = ∑ j, if j=i then (s.b:ℝ) else 0 := by simp
  rw [y,amount,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases g : j=i
  · subst j
    have z : ¬ visible (K.job i) t r := by unfold visible;omega
    simp [z,splitLine,d]
  have nn := (q.1 j).1
  by_cases m : visible (K.job j) t r
  · have u := pass_start a i b c unique m
    change _ ≤ if j=i then _ else if (K.splitLine w).active ((K.splitLine w).l i) j then f j else 0
    simp [g,u,m]
  simp [m,g];split <;> first | assumption | exact le_rfl

theorem amount_end (i : K.Id) (b : (K.job i).r=t) (c : (K.job i).j=r+1)
    (d : (K.job i).d=s.b)
    (unique : ∀ j, (K.job j).j = r+1 → (K.job j).r=t → j=i) :
    K.amount f t r ≤ C + f i := by
  classical
  have h := add_le_add_left (q.2 (i,true)) (f i)
  rw [Nat.cast_add] at h
  have y : (s.b:ℝ) = ∑ j, if j=i then (s.b:ℝ) else 0 := by simp
  have z : f i = ∑ j, if j=i then f j else 0 := by simp
  have g : K.amount f t r + s.b ≤ (K.splitLine w).serveFrac f (i,true) + f i := by
    rw [y,z,amount,Line.serveFrac,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases u : j=i
    · subst j
      have nn := (q.1 i).1
      simp only [if_true]
      change _ ≤ ((K.job i).d:ℝ)+f i
      rw [d];split <;> linarith
    have nn := (q.1 j).1
    by_cases m : visible (K.job j) t r
    · have w' := pass_end a i b c unique u m
      change _ ≤ (if j=i then _ else if (K.splitLine w).active ((K.splitLine w).r i) j then f j else 0) + _
      simp [u,w',m]
    simp [m,u];split <;> first | assumption | exact le_rfl
  linarith

end Calendar
end
end Twin
