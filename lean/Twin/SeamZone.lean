import Twin.SeamVacant

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

def start (s : Spec) (W n d : ℕ) := if d=s.a then W else W+n*s.L
def volume (s : Spec) (W n : ℕ) := W+n*s.L+n*s.L

def home (N : Net) (s : Spec) (W : ℕ) (k : N.Id) :=
  start s W N.count (N.job k).d + (N.job k).d * N.num.code k

def zone (s : Spec) (W n d u : ℕ) :=
  start s W n d ≤ u ∧ u+d ≤ start s W n d+n*s.L

theorem roomLow (a : zone s W n d U) : W ≤ U := by
  unfold zone start at a
  split at a <;> omega

theorem roomHigh (a : zone s W n d U) : U+d ≤ volume s W n := by
  unfold volume
  unfold zone start at a
  split at a <;> omega

theorem roomBoth (a : zone s W n s.a U) (b : zone s W n s.b V) :
    Apart U s.a V s.b := by
  unfold zone start at a b
  rw [if_pos rfl] at a
  rw [if_neg s.hab.ne'] at b
  exact Or.inl (a.2.trans b.1)

theorem start_multiple (a : s.size d) (g : s.L ∣ W) : d ∣ start s W n d := by
  apply aligned a
  unfold start
  split
  · exact g
  exact dvd_add g (dvd_mul_left _ _)

theorem in_zone {k} (h : d*m=s.L) (l : k<n*m) :
    zone s W n d (start s W n d+d*k) := by
  constructor
  · exact Nat.le_add_right _ _
  rw [add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left d l).trans
    (by rw [mul_left_comm,h])) _

theorem at_home (h : Gap.Pair.Straight N s T) (W : ℕ) (k : N.Id) :
    zone s W N.count (N.job k).d (home N s W k) := by
  unfold home
  have b (r) (e : 0<r) : N.num.code k<N.count*r :=
    lt_of_lt_of_le (N.num.bound k) (Nat.le_mul_of_pos_right _ e)
  rcases h.good.sizes k with e|e
  · rw [e]
    exact in_zone s.a_mul_m (b _ s.m_pos)
  rw [e]
  exact in_zone s.b_mul_h (b _ s.h_pos)

theorem distinct_zone (a : s.size d) (b : s.size e) (k : d≠e)
    (x : zone s W n d U) (y : zone s W n e V) : Apart U d V e := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · contradiction
  · exact roomBoth x y
  · exact (roomBoth y x).symm
  contradiction

theorem home_layout (h : Gap.Pair.Straight N s T) (p : N.Pick)
    (g : s.L∣W) (l : d≤W) : Layout N p T (volume s W N.count) d (home N s W) := by
  refine ⟨fun k _ => ⟨dvd_add (start_multiple (h.good.sizes k) g) (dvd_mul_right ..),
    roomHigh (at_home h W k)⟩,?_,fun k _ _ _ => l.trans (roomLow (at_home h W k))⟩
  intro t k r ne _ _ _ _
  by_cases z : (N.job k).d=(N.job r).d
  · unfold home
    rw [z]
    exact ordered_cells _ _ fun eq => ne (N.num.unique eq)
  exact distinct_zone (h.good.sizes k) (h.good.sizes r) z (at_home h W k) (at_home h W r)

end
end Twin.Seam

