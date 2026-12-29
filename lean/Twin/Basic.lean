import Twin.Enumeration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The two costs use positive integral units. Scaling the time axis by a*b
makes both durations integral. A network has one Boolean per individual job.
-/
namespace Twin

structure Spec where
  a : ℕ
  b : ℕ
  ca : ℕ
  cb : ℕ
  ha : 0 < a
  hab : a < b
  hca : 0 < ca
  hcb : 0 < cb

namespace Spec
variable (s : Spec)

def L := Nat.lcm s.a s.b
def m := s.L / s.a
def h := s.L / s.b
def x := s.b * s.ca
def y := s.a * s.cb
def scale := s.a * s.b
def fee (d : ℕ) := if d = s.a then s.ca else s.cb
def size (d : ℕ) : Prop := d = s.a ∨ d = s.b
def time (d : ℕ) := if d = s.a then s.x else s.y

theorem hb : 0 < s.b := lt_trans s.ha s.hab
theorem hx : 0 < s.x := Nat.mul_pos s.hb s.hca
theorem hy : 0 < s.y := Nat.mul_pos s.ha s.hcb
theorem scale_pos : 0 < s.scale := Nat.mul_pos s.ha s.hb
theorem L_pos : 0 < s.L := Nat.lcm_pos s.ha s.hb
@[simp] theorem a_mul_m : s.a * s.m = s.L := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
@[simp] theorem b_mul_h : s.b * s.h = s.L := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
theorem a_le : s.a ≤ s.L := Nat.le_of_dvd s.L_pos (Nat.dvd_lcm_left _ _)
theorem b_le : s.b ≤ s.L := Nat.le_of_dvd s.L_pos (Nat.dvd_lcm_right _ _)
theorem m_pos : 0 < s.m := Nat.div_pos s.a_le s.ha
theorem h_pos : 0 < s.h := Nat.div_pos s.b_le s.hb
theorem a_short : s.a * (s.m - 1) + s.a = s.L := by
  have e : s.m - 1 + 1 = s.m := by have := s.m_pos; omega
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, e, s.a_mul_m]
@[simp] theorem fee_a : s.fee s.a = s.ca := by simp [fee]
@[simp] theorem fee_b : s.fee s.b = s.cb := by simp [fee, s.hab.ne']
@[simp] theorem time_a : s.time s.a = s.x := by simp [time]
@[simp] theorem time_b : s.time s.b = s.y := by simp [time, s.hab.ne']
theorem unit_price {d : ℕ} (hd : s.size d) : s.scale * s.fee d = d * s.time d := by
  rcases hd with rfl | rfl <;> simp [scale, x, y] <;> ring
theorem pos {d : ℕ} (hd : s.size d) : 0 < d := hd.elim (fun h => h ▸ s.ha) (fun h => h ▸ s.hb)
theorem small {d : ℕ} (hd : s.size d) : d ≤ s.b := by
  rcases hd with rfl | rfl
  · exact s.hab.le
  · exact le_rfl
end Spec

structure Job where
  l : ℕ
  i : ℕ
  r : ℕ
  j : ℕ
  d : ℕ
  deriving DecidableEq, Repr

structure Net where
  Id : Type
  [fin : Fintype Id]
  job : Id → Job
  num : Number Id

attribute [instance] Net.fin

namespace Net

abbrev Pick (N : Net) := N.Id → Bool

def plus (N M : Net) : Net where
  Id := N.Id ⊕ M.Id
  job := Sum.elim N.job M.job
  num := N.num.sum M.num

def count (N : Net) := Fintype.card N.Id

@[simp] theorem count_plus (N M : Net) : (N.plus M).count = N.count + M.count :=
  Fintype.card_sum

def eval (N : Net) (p : N.Pick) (f : Job → ℕ) : ℕ :=
  ∑ i, if p i then f (N.job i) else 0

variable {N M : Net}
theorem eval_plus (p : (N.plus M).Pick) (f : Job → ℕ) :
    (N.plus M).eval p f = N.eval (p ∘ Sum.inl) f + M.eval (p ∘ Sum.inr) f := by
  change (∑ i : N.Id ⊕ M.Id, if p i then f (Sum.elim N.job M.job i) else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

def gain (N : Net) (s : Spec) (p : N.Pick) := N.eval p fun e => s.fee e.d
def level (N : Net) (p : N.Pick) (t : ℕ) :=
  N.eval p fun e => if e.l ≤ t ∧ t < e.r then e.d else 0
def starts (N : Net) (p : N.Pick) (t r : ℕ) :=
  N.eval p fun e => if e.l = t ∧ e.i ≤ r then e.d else 0
def stops (N : Net) (p : N.Pick) (t r : ℕ) :=
  N.eval p fun e => if e.r = t ∧ e.j ≤ r then e.d else 0

@[simp] theorem level_plus (p : (N.plus M).Pick) (t : ℕ) :
    (N.plus M).level p t = N.level (p ∘ Sum.inl) t + M.level (p ∘ Sum.inr) t :=
  eval_plus p _
@[simp] theorem starts_plus (p : (N.plus M).Pick) (t r : ℕ) :
    (N.plus M).starts p t r = N.starts (p ∘ Sum.inl) t r + M.starts (p ∘ Sum.inr) t r :=
  eval_plus p _
@[simp] theorem stops_plus (p : (N.plus M).Pick) (t r : ℕ) :
    (N.plus M).stops p t r = N.stops (p ∘ Sum.inl) t r + M.stops (p ∘ Sum.inr) t r :=
  eval_plus p _

/-- All jobs lie within [lo,hi] and all columns are bounded by w. -/
structure Good (N : Net) (s : Spec) (w lo hi : ℕ) : Prop where
  bounds : ∀ i, lo ≤ (N.job i).l ∧ (N.job i).l < (N.job i).r ∧ (N.job i).r ≤ hi
  cols : ∀ i, (N.job i).i ≤ w ∧ (N.job i).j ≤ w
  sizes : ∀ i, s.size (N.job i).d
  span : ∀ i, (N.job i).r - (N.job i).l = s.time (N.job i).d

variable {s : Spec} {w u v z C : ℕ}

theorem Good.plus (a : N.Good s w u v) (b : M.Good s w u v) :
    (N.plus M).Good s w u v := by
  constructor
  · rintro (i|i)
    · exact a.bounds i
    · exact b.bounds i
  · rintro (i|i)
    · exact a.cols i
    · exact b.cols i
  · rintro (i|i)
    · exact a.sizes i
    · exact b.sizes i
  · rintro (i|i)
    · exact a.span i
    · exact b.span i

theorem Good.widen {l r : ℕ} (a : N.Good s w u v) (h : l ≤ u) (g : v ≤ r) :
    N.Good s w l r := by
  refine ⟨fun i => ?_, a.cols, a.sizes, a.span⟩
  have := a.bounds i
  omega

theorem Good.join (a : N.Good s w u v) (b : M.Good s w v z)
    (hu : u ≤ v) (hv : v ≤ z) : (N.plus M).Good s w u z :=
  (a.widen le_rfl hv).plus (b.widen hu le_rfl)

theorem eval_zero {p : N.Pick} {f : Job → ℕ} (h : ∀ i, f (N.job i) = 0) :
    N.eval p f = 0 := by simp [eval, h]

theorem Good.off (a : N.Good s w u v) (p : N.Pick) (t : ℕ) (h : t < u ∨ v ≤ t) :
    N.level p t = 0 := by
  apply eval_zero
  intro i
  have := a.bounds i
  split <;> omega

theorem Good.noStart (a : N.Good s w u v) (p : N.Pick) (t r : ℕ) (h : t < u ∨ v ≤ t) :
    N.starts p t r = 0 := by
  apply eval_zero
  intro i
  have := a.bounds i
  split <;> omega

theorem Good.noStop (a : N.Good s w u v) (p : N.Pick) (t r : ℕ) (h : t ≤ u ∨ v < t) :
    N.stops p t r = 0 := by
  apply eval_zero
  intro i
  have := a.bounds i
  split <;> omega

/-- Saturated gaps and all interior same-day inequalities. -/
structure Packed (N : Net) (p : N.Pick) (C u v : ℕ) : Prop where
  full : ∀ t, u ≤ t → t < v → N.level p t = C
  bal : ∀ t, u < t → t < v → ∀ r, N.starts p t r ≤ N.stops p t r

/-- The middle joint is the only new condition. A plan chooses each job once. -/
theorem packed_plus (a : N.Good s w u v) (b : M.Good s w v z)
    (hu : u < v) (hv : v < z) (p : (N.plus M).Pick) :
    (N.plus M).Packed p C u z ↔
    N.Packed (p ∘ Sum.inl) C u v ∧ M.Packed (p ∘ Sum.inr) C v z ∧
    ∀ r, M.starts (p ∘ Sum.inr) v r ≤ N.stops (p ∘ Sum.inl) v r := by
  constructor
  · intro q
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro t l h
      simpa [b.off _ t (.inl h)] using q.full t l (h.trans hv)
    · intro t l h r
      simpa [b.noStart _ t r (.inl h), b.noStop _ t r (.inl h.le)] using
        q.bal t l (h.trans hv) r
    · intro t l h
      simpa [a.off _ t (.inr l)] using q.full t (hu.le.trans l) h
    · intro t l h r
      simpa [a.noStart _ t r (.inr l.le), a.noStop _ t r (.inr l)] using
        q.bal t (hu.trans l) h r
    · intro r
      simpa [a.noStart _ v r (.inr le_rfl), b.noStop _ v r (.inl le_rfl)] using
        q.bal v hu hv r
  · rintro ⟨c,d,e⟩
    constructor
    · intro t l h
      by_cases g : t < v
      · simp [b.off _ t (.inl g), c.full t l g]
      · have m : v ≤ t := le_of_not_gt g
        simp [a.off _ t (.inr m), d.full t m h]
    · intro t l h r
      rcases lt_trichotomy t v with g|g|g
      · simpa [b.noStart _ t r (.inl g), b.noStop _ t r (.inl g.le)] using c.bal t l g r
      · subst t
        simpa [a.noStart _ v r (.inr le_rfl), b.noStop _ v r (.inl le_rfl)] using e r
      · simpa [a.noStart _ t r (.inr g.le), a.noStop _ t r (.inr g)] using d.bal t g h r

end Net
end Twin
