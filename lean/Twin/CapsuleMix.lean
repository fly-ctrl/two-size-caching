import Twin.Gate

/-!
One conflict test, placed between two large-size checkpoints.
Only one job changes columns. Its source is last and its destination first.
-/
namespace Twin.Capsule.Mix
open Row
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)

def mid (v : Fin n) := if v ∈ M then t+s.x else t+s.y
def finish (s : Spec) (t : ℕ) := t+s.x+s.y

theorem interior (v : Fin n) : t < mid s M t v ∧ mid s M t v < finish s t := by
  have := s.hx
  have := s.hy
  unfold mid finish
  split <;> omega

theorem pos : t < finish s t := by
  have := s.hx
  unfold finish
  omega

def first : Bundle n :=
  ⟨fun v => if v ∈ M then (2*s.m) - 1 else (2*s.h),
   fun v => ⟨t, v.val+1, mid s M t v, v.val+1, if v ∈ M then s.a else s.b⟩⟩
def last : Bundle n :=
  ⟨fun v => if v ∈ M then (2*s.h) else (2*s.m),
   fun v => ⟨mid s M t v, v.val+1, finish s t, v.val+1, if v ∈ M then s.b else s.a⟩⟩
def back (s : Spec) (n t : ℕ) : Net where
  Id := Unit
  num := Number.unit
  job _ := ⟨t, n+1, t+s.x, 0, s.a⟩

abbrev net := ((first s M t).net.plus (last s M t).net).plus (back s n t)

theorem good : (net s M t).Good s (n+1) t (finish s t) := by
  have := s.hx
  have := s.hy
  apply Net.Good.plus
  · apply Net.Good.plus
    · apply Bundle.good
      · intro v
        exact ⟨le_rfl, (interior s M t v).1, (interior s M t v).2.le⟩
      · intro v
        simp [first, v.isLt.le]
      · intro v
        by_cases h : v ∈ M <;> simp [Spec.size, first, h]
      · intro v
        by_cases h : v ∈ M <;> simp [first, mid, h]
    · apply Bundle.good
      · intro v
        exact ⟨(interior s M t v).1.le, (interior s M t v).2, le_rfl⟩
      · intro v
        simp [last, v.isLt.le]
      · intro v
        by_cases h : v ∈ M <;> simp [Spec.size, last, h]
      · intro v
        by_cases h : v ∈ M <;> simp [last, mid, h, finish]
        omega
  · constructor
    · intro i
      simp [back, finish, s.hx]
    · intro i
      simp [back]
    · intro i
      exact Or.inl rfl
    · intro i
      simp [back]

theorem count :
    (net s M t).count + M.card = n * ((2*s.m) + (2*s.h)) + 1 := by
  have hm := s.m_pos
  have h0 : (back s n t).count = 1 := by change Fintype.card Unit = 1; exact Fintype.card_unique
  have h1 : ∑ v : Fin n,
      ((first s M t).num v + (last s M t).num v + if v ∈ M then 1 else 0) =
      n * ((2*s.m) + (2*s.h)) := by
    calc
      _ = ∑ _v : Fin n, ((2*s.m) + (2*s.h)) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v ∈ M <;> simp [first, last, h] <;> omega
      _ = _ := by simp
  simp only [Finset.sum_add_distrib] at h1
  have h2 : (∑ v : Fin n, if v ∈ M then 1 else 0) = M.card := by simp
  simp only [net, Net.count_plus, h0, Bundle.count_net]
  omega

variable (p : (net s M t).Pick)
def left : (first s M t).Pick := fun i => p (.inl (.inl i))
def right : (last s M t).Pick := fun i => p (.inl (.inr i))
def z := (first s M t).row (left s M t p)
def w := (last s M t).row (right s M t p)
def δ := if p (.inr ()) then s.a else 0

theorem delta_le : δ s M t p ≤ s.a := by unfold δ; split <;> omega

theorem ordinary {v : Fin n} (h : v ∉ M) : s.b ∣ z s M t p v ∧ s.a ∣ w s M t p v := by
  simpa [z, w, first, last, h] using
    And.intro ((first s M t).row_dvd (left s M t p) v)
      ((last s M t).row_dvd (right s M t p) v)

theorem marked {v : Fin n} (h : v ∈ M) : z s M t p v + s.a ≤ 2*s.L := by
  have h' := (first s M t).row_le (left s M t p) v
  have hh : z s M t p v ≤ s.a * ((2*s.m) - 1) := by simpa [z, first, h] using h'
  have e : s.a * ((2*s.m) - 1)+s.a = 2*s.L := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := s.m_pos;omega)]
    rw [Nat.mul_left_comm,s.a_mul_m]
  omega

/-- The amount of a row whose own turnover time is d, up through column r. -/
def part (V : Row n) (d r : ℕ) :=
  ∑ v, if mid s M t v = d ∧ v.val < r then V v else 0

theorem level (u : ℕ) :
    (net s M t).level p u =
      (∑ v, if t ≤ u ∧ u < mid s M t v then z s M t p v else 0) +
      (∑ v, if mid s M t v ≤ u ∧ u < finish s t then w s M t p v else 0) +
      (if t ≤ u ∧ u < t+s.x then δ s M t p else 0) := by
  unfold net
  rw [Net.level_plus, Net.level_plus, Bundle.level, Bundle.level]
  congr 1
  · change (∑ _i : Unit, if p (.inr ()) then
        (if t ≤ u ∧ u < t+s.x then s.a else 0) else 0) = _
    by_cases h : p (.inr ()) = true <;> simp [δ, h]

theorem level_in : (net s M t).level p t = (∑ v, z s M t p v) + δ s M t p := by
  have l : ∀ v, t < mid s M t v := fun v => (interior s M t v).1
  have g : ∀ v, ¬ mid s M t v ≤ t := fun v => not_le.mpr (l v)
  rw [level]
  simp [l, g, s.hx]

theorem starts_in (r : ℕ) :
    (net s M t).starts p t r = pre (z s M t p) r + (if n < r then δ s M t p else 0) := by
  have neq : ∀ v, mid s M t v ≠ t := fun v => (interior s M t v).1.ne'
  unfold net
  rw [Net.starts_plus, Net.starts_plus, Bundle.starts, Bundle.starts]
  have h : (back s n t).starts (p ∘ Sum.inr) t r = if n < r then δ s M t p else 0 := by
    change (∑ _i : Unit, if p (.inr ()) then
        (if t = t ∧ n+1 ≤ r then s.a else 0) else 0) = _
    by_cases q : p (.inr ()) = true <;> simp [δ, q, Nat.succ_le_iff]
  rw [h]
  simp [first, last, neq, pre, z, Nat.succ_le_iff]
  rfl

theorem stops_out (r : ℕ) : (net s M t).stops p (finish s t) r = pre (w s M t p) r := by
  have neq : ∀ v, mid s M t v ≠ finish s t := fun v => (interior s M t v).2.ne
  unfold net
  rw [Net.stops_plus, Net.stops_plus, Bundle.stops, Bundle.stops]
  have h : (back s n t).stops (p ∘ Sum.inr) (finish s t) r = 0 := by
    apply Net.eval_zero
    intro i
    simp [back, finish, s.hy.ne']
  rw [h]
  simp [first, last, neq, pre, w, Nat.succ_le_iff]
  rfl

theorem starts_mid {d : ℕ} (l : t < d) (r : ℕ) :
    (net s M t).starts p d r = part s M t (w s M t p) d r := by
  unfold net
  rw [Net.starts_plus, Net.starts_plus, Bundle.starts, Bundle.starts]
  have h : (back s n t).starts (p ∘ Sum.inr) d r = 0 := by
    apply Net.eval_zero
    intro i
    simp [back, l.ne]
  rw [h]
  simp [first, last, l.ne, part, w, Nat.succ_le_iff]
  rfl

theorem stops_mid {d : ℕ} (g : d < finish s t) (r : ℕ) :
    (net s M t).stops p d r = part s M t (z s M t p) d r +
      (if t+s.x = d then δ s M t p else 0) := by
  unfold net
  rw [Net.stops_plus, Net.stops_plus, Bundle.stops, Bundle.stops]
  have h : (back s n t).stops (p ∘ Sum.inr) d r =
      if t+s.x = d then δ s M t p else 0 := by
    change (∑ _i : Unit, if p (.inr ()) then
        (if t+s.x = d ∧ 0 ≤ r then s.a else 0) else 0) = _
    by_cases q : p (.inr ()) = true <;> simp [δ, q]
  rw [h]
  simp [first, last, g.ne', part, z, Nat.succ_le_iff]
  rfl

end Twin.Capsule.Mix
