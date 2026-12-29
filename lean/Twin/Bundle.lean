import Twin.Rows

/-! Rows of parallel copies. Here and throughout, the copies have separate identities. -/
namespace Twin

structure Bundle (n : ℕ) where
  num : Fin n → ℕ
  task : Fin n → Job

namespace Bundle
variable {n : ℕ} (B : Bundle n)

private theorem prefix_inc (r q : ℕ) (le : r ≤ q) : Row.pre B.num r ≤ Row.pre B.num q := by
  unfold Row.pre
  apply Finset.sum_le_sum
  intro v _
  split_ifs <;> omega

private theorem ordered (i j : Σ v : Fin n, Fin (B.num v)) (lt : i.1 < j.1) :
    Row.pre B.num i.1.val + i.2.val < Row.pre B.num j.1.val + j.2.val := by
  have f := B.prefix_inc (i.1.val+1) j.1.val lt
  rw [Row.pre_step] at f
  omega

def numbers : Number (Σ v : Fin n, Fin (B.num v)) where
  code i := Row.pre B.num i.1.val + i.2.val
  bound := by
    rintro ⟨v,j⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have f := Row.pre_le B.num (v.val+1)
    rw [Row.pre_step] at f
    exact (Nat.add_lt_add_left j.isLt _).trans_le f
  unique := by
    intro i j e
    rcases lt_trichotomy i.1 j.1 with g|g|g
    · exact ((B.ordered i j g).ne e).elim
    · obtain ⟨x,p⟩ := i
      obtain ⟨y,q⟩ := j
      change x = y at g
      subst y
      exact congrArg (Sigma.mk x) (Fin.ext (Nat.add_left_cancel e))
    · exact ((B.ordered j i g).ne e.symm).elim

def net : Net where
  Id := Σ v : Fin n, Fin (B.num v)
  job i := B.task i.1
  num := B.numbers

abbrev Pick := B.net.Pick

theorem count_net : B.net.count = ∑ v, B.num v := by
  change Fintype.card (Σ v : Fin n, Fin (B.num v)) = _
  simp [Fintype.card_sigma]

def chosen (p : B.Pick) (v : Fin n) :=
  (Finset.univ.filter fun j : Fin (B.num v) => p ⟨v,j⟩ = true).card

def row (p : B.Pick) : Row n := fun v => (B.task v).d * B.chosen p v

theorem row_le (p : B.Pick) (v : Fin n) : B.row p v ≤ (B.task v).d * B.num v := by
  apply Nat.mul_le_mul_left
  unfold chosen
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem row_dvd (p : B.Pick) (v : Fin n) : (B.task v).d ∣ B.row p v :=
  dvd_mul_right _ _

def take (S : Finset (Fin n)) : B.Pick := fun i => decide (i.1 ∈ S)

theorem take_row (S : Finset (Fin n)) (v : Fin n) :
    B.row (B.take S) v = if v ∈ S then (B.task v).d * B.num v else 0 := by
  by_cases h : v ∈ S <;> simp [row, chosen, take, h]

theorem eval_net (p : B.Pick) (f : Job → ℕ) :
    B.net.eval p f = ∑ v, f (B.task v) * B.chosen p v := by
  change (∑ i : (Σ v : Fin n, Fin (B.num v)), if p i then f (B.task i.1) else 0) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const]
  simp [chosen, Nat.mul_comm]

theorem starts (p : B.Pick) (t r : ℕ) :
    B.net.starts p t r =
    ∑ v, if (B.task v).l = t ∧ (B.task v).i ≤ r then B.row p v else 0 := by
  rw [Net.starts, eval_net]
  simp [ite_mul, row]

theorem stops (p : B.Pick) (t r : ℕ) :
    B.net.stops p t r =
    ∑ v, if (B.task v).r = t ∧ (B.task v).j ≤ r then B.row p v else 0 := by
  rw [Net.stops, eval_net]
  simp [ite_mul, row]

theorem level (p : B.Pick) (t : ℕ) :
    B.net.level p t =
    ∑ v, if (B.task v).l ≤ t ∧ t < (B.task v).r then B.row p v else 0 := by
  rw [Net.level, eval_net]
  simp [ite_mul, row]

theorem good {s : Spec} {w lo hi : ℕ}
    (bounds : ∀ v, lo ≤ (B.task v).l ∧ (B.task v).l < (B.task v).r ∧ (B.task v).r ≤ hi)
    (cols : ∀ v, (B.task v).i ≤ w ∧ (B.task v).j ≤ w)
    (sizes : ∀ v, s.size (B.task v).d)
    (span : ∀ v, (B.task v).r - (B.task v).l = s.time (B.task v).d) :
    B.net.Good s w lo hi :=
  ⟨fun i => bounds i.1, fun i => cols i.1, fun i => sizes i.1, fun i => span i.1⟩

end Bundle

/-- A checkpoint consists of h copies of the large size at each column. -/
def check (s : Spec) (n t : ℕ) : Bundle n :=
  ⟨fun _ => s.h, fun v => ⟨t, v.val+1, t+s.y, v.val+1, s.b⟩⟩

namespace check
variable (s : Spec) (n t : ℕ)

theorem good : (check s n t).net.Good s (n+1) t (t+s.y) := by
  apply Bundle.good
  · intro v
    simp [check, s.hy]
  · intro v
    simp [check, v.isLt.le]
  · intro v
    exact Or.inr rfl
  · intro v
    simp [check]

theorem count : (check s n t).net.count = n*s.h := by
  rw [Bundle.count_net]
  simp [check]

variable (p : (check s n t).Pick)

@[simp] theorem starts (r : ℕ) : (check s n t).net.starts p t r =
    Row.pre ((check s n t).row p) r := by
  rw [Bundle.starts]
  simp [check, Row.pre, Nat.succ_le_iff]

@[simp] theorem stops (r : ℕ) : (check s n t).net.stops p (t+s.y) r =
    Row.pre ((check s n t).row p) r := by
  rw [Bundle.stops]
  simp [check, Row.pre, Nat.succ_le_iff]

theorem packed {C : ℕ} : (check s n t).net.Packed p C t (t+s.y) ↔
    Row.State s C ((check s n t).row p) := by
  constructor
  · intro q
    constructor
    · have := q.full t le_rfl (by have := s.hy; omega)
      rw [Bundle.level] at this
      simpa [check, s.hy] using this
    · intro v
      exact ((check s n t).row_le p v).trans_eq s.b_mul_h
    · intro v
      exact (check s n t).row_dvd p v
  · intro q
    constructor
    · intro u l h
      rw [Bundle.level]
      simpa [check, l, h] using q.total
    · intro u l h r
      rw [Bundle.starts, Bundle.stops]
      simp [check, l.ne, h.ne']

@[simp] theorem take (S : Finset (Fin n)) :
    (check s n t).row ((check s n t).take S) = Row.mark s S := by
  funext v
  rw [Bundle.take_row]
  simp [check, Row.mark]

end check
end Twin
