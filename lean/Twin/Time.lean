import Twin.Basic

/-!
A cut is taken immediately after a column. The same selection is used in the
area identity, all the cut inequalities and the chronological factorization.
-/
namespace Twin
namespace Net

def visible (e : Job) (t r : ℕ) : Prop :=
  (e.l < t ∨ (e.l = t ∧ e.i ≤ r)) ∧ (t < e.r ∨ (e.r = t ∧ r < e.j))

instance (e : Job) (t r : ℕ) : Decidable (visible e t r) := by unfold visible; infer_instance

def load (N : Net) (p : N.Pick) (t r : ℕ) :=
  N.eval p fun e => if visible e t r then e.d else 0

def Fits (N : Net) (p : N.Pick) (C : ℕ) : Prop := ∀ t r, N.load p t r ≤ C

variable {N : Net} {s : Spec} {w T C : ℕ}

theorem Good.atLast (a : N.Good s w 0 T) (p : N.Pick) (t : ℕ) :
    N.load p t w = N.level p t := by
  unfold load level eval
  apply Finset.sum_congr rfl
  intro i _
  have h := a.cols i
  have e : visible (N.job i) t w ↔ (N.job i).l ≤ t ∧ t < (N.job i).r := by
    unfold visible
    omega
  simp [e]

theorem Good.account (a : N.Good s w 0 T) (p : N.Pick) (t r : ℕ) (ht : 0 < t) :
    N.load p t r + N.stops p t r = N.level p (t-1) + N.starts p t r := by
  unfold load stops level starts eval
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := a.bounds i
  by_cases hpi : p i = true
  · simp only [hpi, if_true, visible]
    grind
  · simp [hpi]

theorem Good.first (a : N.Good s w 0 T) (p : N.Pick) (r : ℕ) :
    N.load p 0 r ≤ N.level p 0 := by
  unfold load level eval
  apply Finset.sum_le_sum
  intro i _
  have h := a.bounds i
  simp only [visible]
  grind

theorem Good.area (a : N.Good s w 0 T) (p : N.Pick) :
    s.scale * N.gain s p = ∑ t ∈ Finset.range T, N.level p t := by
  unfold gain level eval
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i = true
  · simp only [hi, if_true]
    have e : (Finset.range T).filter (fun t => (N.job i).l ≤ t ∧ t < (N.job i).r) =
        Finset.Ico (N.job i).l (N.job i).r := by
      ext t
      have := a.bounds i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, e, Finset.sum_const, Nat.card_Ico,
        a.span i, s.unit_price (a.sizes i), Nat.mul_comm]
    simp
  · simp [hi]

theorem Good.bound (a : N.Good s w 0 T) (p : N.Pick) (hp : N.Fits p C) :
    s.scale * N.gain s p ≤ T * C := by
  rw [a.area]
  calc
    _ ≤ ∑ _t ∈ Finset.range T, C :=
      Finset.sum_le_sum fun t _ => a.atLast p t ▸ hp t w
    _ = _ := by simp

theorem Good.packed_iff (a : N.Good s w 0 T) (p : N.Pick) :
    N.Packed p C 0 T ↔ N.Fits p C ∧ T * C ≤ s.scale * N.gain s p := by
  constructor
  · intro q
    constructor
    · intro t r
      by_cases ht : t < T
      · by_cases h : t = 0
        · subst t
          exact (a.first p r).trans_eq (q.full 0 le_rfl ht)
        have := a.account p t r (by omega)
        have := q.bal t (by omega) ht r
        have := q.full (t-1) (by omega) (by omega)
        omega
      · by_cases h : t = T ∧ 0 < t
        · have := a.noStart p t r (.inr (by omega))
          have := a.account p t r h.2
          have := q.full (t-1) (by omega) (by omega)
          omega
        have z : N.load p t r = 0 := by
          apply eval_zero
          intro i
          have := a.bounds i
          apply if_neg
          unfold visible
          omega
        rw [z]
        omega
    · rw [a.area]
      exact le_of_eq (by
        calc
          _ = ∑ _t ∈ Finset.range T, C := by simp
          _ = _ := Finset.sum_congr rfl fun t h =>
            (q.full t (Nat.zero_le _) (Finset.mem_range.mp h)).symm)
  · rintro ⟨fit, reach⟩
    have eq := le_antisymm (a.bound p fit) reach
    rw [a.area] at eq
    have full : ∀ t, t < T → N.level p t = C := by
      have h : ∀ t ∈ Finset.range T, N.level p t ≤ C :=
        fun t _ => a.atLast p t ▸ fit t w
      have e : ∑ t ∈ Finset.range T, N.level p t = ∑ _t ∈ Finset.range T, C := by
        simpa using eq
      exact fun t ht => (Finset.sum_eq_sum_iff_of_le h).mp e t (Finset.mem_range.mpr ht)
    refine ⟨fun t _ => full t, ?_⟩
    intro t ht lt r
    have := fit t r
    have := a.account p t r ht
    have := full (t-1) (by omega)
    omega

end Net
end Twin
