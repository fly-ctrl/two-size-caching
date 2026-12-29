import Twin.Trajectory

/-!
Chained Multicolored Clique. The vertices have layer numbers and colors.
On the upper triangle, an entry true means an edge. Layers are 0 through r.
The source condition is a single global choice, checked on each pair of layers.
-/
namespace Twin

structure Chain (k v : ℕ) where
  level : Fin v → ℕ
  color : Fin v → Fin k
  edge : Graph v

namespace Chain
variable {v k : ℕ} (C : Chain k v)

def link (x y : Fin v) := C.edge (min x y) (max x y)

def Clique (r : ℕ) :=
  ∃ X : ℕ → Fin k → Fin v,
    (∀ u, u ≤ r → ∀ i, C.level (X u i) = u ∧ C.color (X u i) = i) ∧
    ∀ t, t < r → ∀ u, t ≤ u → u ≤ t+1 → ∀ w, t ≤ w → w ≤ t+1 →
      ∀ i j, (u,i) ≠ (w,j) → C.link (X u i) (X w j) = true

abbrev Cell (k : ℕ) := Fin k × Bool
abbrev Slot (k : ℕ) := Cell k × Bool

def parity (t : ℕ) := decide (t % 2 = 1)
def bank (t : ℕ) (b : Bool) := if b = parity t then t else t+1

theorem parity_succ (t : ℕ) : parity (t+1) ≠ parity t := by
  unfold parity
  by_cases h : t % 2 = 1
  · simp [h,show (t+1)%2 ≠ 1 by omega]
  · simp [h,show (t+1)%2 = 1 by omega]

theorem bounds (t : ℕ) (b : Bool) : t ≤ bank t b ∧ bank t b ≤ t+1 := by
  unfold bank
  split <;> omega

@[simp] theorem here (t : ℕ) : bank t (parity t) = t := by simp [bank]
@[simp] theorem next (t : ℕ) : bank t (parity (t+1)) = t+1 := by
  simp [bank,parity_succ]

theorem two_banks (t : ℕ) (b : Bool) : b = parity t ∨ b = parity (t+1) := by
  have := parity_succ t
  cases b <;> cases h : parity t <;> cases h' : parity (t+1) <;> simp_all

theorem activate {u t : ℕ} (h : t ≤ u) (l : u ≤ t+1) : bank t (parity u) = u := by
  rcases (show u = t ∨ u = t+1 by omega) with rfl|rfl <;> simp

theorem banks_distinct {t : ℕ} {b c : Bool} (h : bank t b = bank t c) : b = c := by
  rcases two_banks t b with e|e <;> rcases two_banks t c with f|f <;> simp_all

def slots (k : ℕ) : Number (Slot k) := (Number.fin k).events.events

@[simp] theorem slot_count (k : ℕ) : Fintype.card (Slot k) = 4*k := by
  unfold Slot Cell
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def side (d : Bool) (x : Fin v) := if d then v-1-x.val else x.val
theorem side_lt (d : Bool) (x : Fin v) : side d x < v := by unfold side; split <;> omega
theorem side_inj (d : Bool) : Function.Injective (@side v d) := by
  intro x y g
  cases d <;> simp [side] at g <;> omega

def width (s : Spec) (v : ℕ) := max v s.m
def group (s : Spec) (v r : ℕ) := (r+1) * width s v
def columns (s : Spec) (k v r : ℕ) := 4*k * group s v r

variable (s : Spec) (r : ℕ)

theorem width_lt (d : Bool) (x : Fin v) : side d x < width s v :=
  (side_lt _ _).trans_le (le_max_left _ _)

def offset (t : ℕ) (i : Slot k) (x : Fin v) :=
  min r (bank t i.1.2) * width s v + side i.2 x

theorem offset_lt (t : ℕ) (i : Slot k) (x : Fin v) :
    offset s r t i x < group s v r := by
  simpa only [Nat.add_zero,offset,group,Nat.succ_eq_add_one] using
    Rank.radix (b:=0) (Nat.lt_succ_of_le (min_le_left r (bank t i.1.2)))
      (width_lt s i.2 x)

def position (t : ℕ) (i : Slot k) (x : Fin v) : Fin (columns s k v r) :=
  ⟨(slots k).code i * group s v r + offset s r t i x,by
    have h := (slots k).bound i
    rw [slot_count] at h
    simpa only [Nat.add_zero,columns] using Rank.radix (b:=0) h (offset_lt s r t i x)⟩

theorem column_inj (t : ℕ) (i : Slot k) :
    Function.Injective (position s r t i : Fin v → _) := by
  intro x y h
  have e := Nat.add_left_cancel (congrArg Fin.val h)
  exact side_inj _ (Nat.add_left_cancel e)

theorem padded : 4*k*s.m ≤ columns s k v r := by
  apply Nat.mul_le_mul_left
  have hw : s.m ≤ width s v := le_max_right _ _
  exact hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem positive (hk : 0 < k) : 0 < columns s k v r :=
  (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hk) s.m_pos).trans_le (padded s r)

def eligible (t : ℕ) (i : Cell k) (x : Fin v) :=
  C.level x = bank t i.2 ∧ C.color x = i.1

instance (t : ℕ) (i : Cell k) (x : Fin v) : Decidable (C.eligible t i x) := by
  unfold eligible
  infer_instance

def allowed (t : ℕ) (i : Slot k) (x : Fin v) (j : Slot k) (y : Fin v) :=
  decide (C.eligible t i.1 x ∧ C.eligible t j.1 y ∧
    (if i.1 = j.1 then x = y else C.link x y = true))

def layout : Layout (Slot k) (Fin v) (columns s k v r) where
  number := slots k
  loc := position s r
  separate := fun t _ i _ x _ h => Rank.radix h (offset_lt s r t i x)
  inject := column_inj s r
  allow := C.allowed

end Chain
end Twin
