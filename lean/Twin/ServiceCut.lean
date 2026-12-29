import Twin.Reset

/-!
Lower bounds on true forced services from cuts in the unsplit schedule.
The second marker is the next start. In the other direction we cross
the first end, whose selected volume has to be subtracted.
-/
namespace Twin
open Finset

namespace Line
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {C : ℕ} {p : I → Bool}

theorem Word.temp (a : L.Word s) (q : L.Fits p C) : L.Possible true p (C+s.b) := by
  intro e
  classical
  have b : L.useAt p (L.atTime e) + (∑ i, if i = e.1 then L.size i else 0) ≤ C+s.b := by
    simpa using Nat.add_le_add (q (L.atTime e)) (s.small (a.sizes e.1))
  apply le_trans _ b
  rw [useAt,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : i = e.1
  · simp [h]
  cases g : p i <;> simp [h]

end Line

namespace Net
variable {N : Net} {s : Spec} {w T C : ℕ} {p : N.Pick}

def paid (N : Net) (p : N.Pick) (i : N.Id) :=
  if p i then (N.job i).d else 0

theorem Good.start_row (a : N.Good s w 0 T) (i : N.Id) {t r : ℕ}
    (b : (N.job i).l = t) (c : (N.job i).i = r+1)
    (q : (N.splitLine w).Possible true p (C+(N.job i).d))
    (unique : ∀ j, (N.job j).j ≠ r+1 ∨ (N.job j).r ≠ t) :
    N.load p t r ≤ C := by
  classical
  have g := q (i,false)
  apply Nat.le_of_add_le_add_right
  apply le_trans _ g
  have z : (N.job i).d = ∑ j, if j=i then (N.job j).d else 0 := by simp
  rw [z,load,eval,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  change _ ≤ if (true=true ∧ j=i) ∨ ((N.splitLine w).active ((N.splitLine w).l i) j ∧
      p j=true) then (N.job j).d else 0
  by_cases e : j=i
  · subst j; simp [visible,b,c]
  by_cases h : visible (N.job j) t r
  · have h₁ : (N.splitLine w).l j < (N.splitLine w).l i := by
      apply Rank.lt (N.tag w) N.num.events
      simp only [tag,Bool.false_eq_true,↓reduceIte]
      obtain d|⟨d,f⟩ := h.1
      · have := Rank.radix (b:=(N.job i).i) d (Nat.lt_succ_of_le (a.cols j).1)
        rw [Nat.succ_eq_add_one] at this
        rw [b]; omega
      rw [b,d,c]; omega
    have h₂ := (a.ordered.cross i j).mpr (by have := unique j; have := h.2; omega)
    cases u : p j <;> simp [e,h,Line.active,h₁.le,h₂]
  simp [e,h]

theorem Good.stop_row (a : N.Good s w 0 T) (i : N.Id) {t r : ℕ}
    (b : (N.job i).r = t) (c : (N.job i).j = r+1)
    (q : (N.splitLine w).Possible true p (C+(N.job i).d))
    (unique : ∀ j, (N.job j).j = r+1 → (N.job j).r = t → j=i) :
    N.load p t r ≤ C + N.paid p i := by
  classical
  have g := Nat.add_le_add_right (q (i,true)) (N.paid p i)
  rw [add_right_comm C] at g
  apply Nat.le_of_add_le_add_right
  apply le_trans _ g
  have z : (N.job i).d = ∑ j, if j=i then (N.job j).d else 0 := by simp
  have y : N.paid p i = ∑ j, if j=i then N.paid p j else 0 := by simp
  rw [z,y,load,eval,Line.service,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  change _ ≤ (if (true=true ∧ j=i) ∨ ((N.splitLine w).active ((N.splitLine w).r i) j ∧
      p j=true) then (N.job j).d else 0) + _
  by_cases e : j=i
  · subst j; cases u : p i <;> simp [paid,u]; split <;> omega
  by_cases h : visible (N.job j) t r
  · have h₁ := (a.ordered.cross j i).mpr (by have := h.1; omega)
    have h₂ : (N.splitLine w).r i < (N.splitLine w).r j := by
      apply Rank.lt (N.tag w) N.num.events
      simp only [tag,↓reduceIte]
      obtain d|⟨d,f⟩ := h.2
      · have := Rank.radix (b:=(N.job j).j) (show (N.job i).r < (N.job j).r by omega)
          (Nat.lt_succ_of_le (a.cols i).2)
        rw [Nat.succ_eq_add_one] at this
        omega
      have m : (N.job j).j ≠ r+1 := fun k => e (unique j k d)
      rw [b,d,c]; omega
    cases u : p j <;> simp [e,h,Line.active,h₁.le,h₂]
  simp [e,h]

end Net
end Twin
