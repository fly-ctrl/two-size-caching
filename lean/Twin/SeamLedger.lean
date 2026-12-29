import Twin.SeamFerry

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}

abbrev scheme (N : Net) (s : Spec) (i j : ℕ) (x y : Fin T → ℕ) :=
  N.plus ((daily s.a i x).plus (daily s.b j y))

def selectAll (p : N.Pick) (s : Spec) (i j : ℕ) (x y : Fin T → ℕ) :
    (scheme N s i j x y).Pick := Sum.elim p (Gap.all _)

theorem scheme_regular (h : Gap.Pair.Straight N s T) (p : N.Pick) :
    Regular s (scheme N s i j x y) T (selectAll p s i j x y) := by
  have z : Gap.all ((daily s.a i x).plus (daily s.b j y)) =
      Sum.elim (Gap.all _) (Gap.all _) := by funext u;cases u <;> rfl
  unfold selectAll
  rw [z]
  exact (regular h p).add ((daily_valid (.inl rfl) i x).add (daily_valid (.inr rfl) j y))

theorem scheme_gain {δ : ℕ} (g : N.gain s q+δ=N.gain s p) :
    (scheme N s i j x y).gain s (selectAll q s i j x y)+δ=
    (scheme N s i j x y).gain s (selectAll p s i j x y) := by
  unfold scheme
  rw [gain_add (N:=N),gain_add (N:=N),add_right_comm]
  exact congrArg (· + ((daily s.a i x).plus (daily s.b j y)).gain s (Gap.all _)) g

theorem scheme_level (i j) (s : Spec) (p : N.Pick) (x y : Fin T → ℕ) (t : Fin T) :
    (scheme N s i j x y).level (selectAll p s i j x y) t.val=
      N.level p t.val+(s.a*x t+s.b*y t) := by
  unfold scheme
  rw [Net.level_plus,Net.level_plus]
  exact congrArg (N.level p t.val+·) (congrArg₂ (·+·)
    (daily_level s.a i x t) (daily_level s.b j y t))

theorem scheme_limit (h : Gap.Pair.Straight N s T) (g : s.a*i+s.b*j<2*s.L)
    (u : (scheme N s i j x y).Pick) : (scheme N s i j x y).stops u T 0 < 2*s.L := by
  unfold scheme
  rw [Net.stops_plus,Net.stops_plus]
  have e : N.stops (u ∘ Sum.inl) T 0=0 := by
    apply Net.eval_zero
    intro k
    simp [(h.posts k).2]
  rw [e,zero_add]
  exact lt_of_le_of_lt (Nat.add_le_add (daily_stops ..) (daily_stops ..)) g

theorem scheme_count (s : Spec) (x y : Fin T → ℕ) (i j) (h : ∀ t : Fin T,
    N.level p t.val+(s.a*x t+s.b*y t)=C) :
    (scheme N s i j x y).count ≤ N.count + T*C := by
  unfold scheme
  rw [Net.count_plus,Net.count_plus,daily_count,daily_count,← sum_add_distrib]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin T,C := by
      apply sum_le_sum
      intro t _
      have := h t
      have := Nat.le_mul_of_pos_left (x t) s.ha
      have := Nat.le_mul_of_pos_left (y t) s.hb
      omega
    _ = _ := by simp

theorem deck_count (N : Net) (s : Spec) (T) :
    (deck N s T).count = N.count+T*s.h := by
  unfold deck
  rw [Net.count_plus,Bundle.count_net]
  simp

end
end Twin.Seam
