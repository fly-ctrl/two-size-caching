import Twin.SharedTrace

/-!
Two service rows at the right end of each date. The two initial periods
are paired to absorb any extra amount before an old end is available.
-/
namespace Twin.Calendar
open Finset

structure Tail (Y T C : ℕ) (X P Q : ℕ → ℕ) : Prop where
  wide : Y+Y ≤ T
  early : ∀ t, t < Y → X t ≤ C + Q t
  new : ∀ t, t+Y+Y ≤ T → X (t+Y) + P t + Q t ≤ C + Q (t+Y)
  old : ∀ t, t+Y < T → X (t+Y) + Q t ≤ C

variable {Y T C : ℕ} {X P Q : ℕ → ℕ}

theorem constant_bound {l c : ℕ} {f : ℕ → ℕ} (u : ∀ i, i < l → f i ≤ c) :
    ∑ i ∈ range l, f i ≤ l*c := by
  simpa using (sum_le_sum (s:=range l) (fun i h => u i (mem_range.mp h)))

theorem constant_exact {l c : ℕ} {f : ℕ → ℕ} (u : ∀ i, i < l → f i ≤ c)
    (h : l*c ≤ ∑ i ∈ range l, f i) : ∀ i, i < l → f i = c := by
  have e : ∑ i ∈ range l, f i = ∑ _i ∈ range l, c := by
    simpa using le_antisymm (constant_bound u) h
  exact fun i m => (sum_eq_sum_iff_of_le (fun i r => u i (mem_range.mp r))).mp e i
    (mem_range.mpr m)

namespace Tail
variable (h : Tail Y T C X P Q)
include h

theorem parts :
    let a := ∑ t ∈ range (Y+Y), X t
    let b := ∑ t ∈ range (T-(Y+Y)), X (Y+Y+t)
    ∑ t ∈ range T, X t = a+b ∧ a ≤ (Y+Y)*C ∧
      ∀ i, i < T-(Y+Y) → X (Y+Y+i) ≤ C := by
  have w := h.wide
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have e := sum_range_add X (Y+Y) (T-(Y+Y))
    rw [Nat.add_sub_of_le w] at e
    exact e
  · rw [sum_range_add,← sum_add_distrib,add_mul,← Nat.mul_add]
    apply constant_bound
    intro i a
    have := h.early i a
    have q := h.old i (by omega)
    rw [add_comm i Y] at q
    omega
  intro i a
  have q := h.old (Y+i) (by omega)
  rw [show Y+i+Y=Y+Y+i by omega] at q
  omega

theorem ceiling : ∑ t ∈ range T, X t ≤ T*C := by
  obtain ⟨e,a,b⟩ := h.parts
  have x := constant_bound (f:=fun i => X (Y+Y+i)) b
  have s := Nat.add_sub_of_le h.wide
  have m := congrArg (· * C) s
  rw [Nat.add_mul] at m
  omega

theorem filled (g : T*C ≤ ∑ t ∈ range T, X t)
    (t : ℕ) (l : Y+Y ≤ t) (r : t < T) : X t = C := by
  obtain ⟨e,a,b⟩ := h.parts
  have m := congrArg (· * C) (Nat.add_sub_of_le h.wide)
  rw [Nat.add_mul] at m
  have c := constant_exact (f:=fun i => X (Y+Y+i)) b (by omega) (t-(Y+Y)) (by omega)
  rw [Nat.add_sub_of_le l] at c
  exact c

theorem second (g : T*C ≤ ∑ t ∈ range T, X t)
    (t : ℕ) (l : Y ≤ t) (r : t+Y < T) : Q t = 0 := by
  have := h.filled g (t+Y) (by omega) r
  have := h.old t r
  omega

theorem absent (g : T*C ≤ ∑ t ∈ range T, X t)
    (t : ℕ) (l : Y ≤ t) (r : t+Y+Y < T) : P t = 0 ∧ Q t = 0 := by
  have a := h.filled g (t+Y) (by omega) (by omega)
  have b := h.second g (t+Y) (by omega) r
  have := h.new t r.le
  omega

end Tail
end Twin.Calendar
