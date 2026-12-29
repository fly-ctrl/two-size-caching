import Twin.BinarySmall

namespace Twin.Binary
open Finset Poly
section

def limit (s : Spec) (m : ℕ) := m*(s.L+s.ca+s.cb+1)+s.b+1

structure Enough (s : Spec) (n t : ℕ) : Prop where
  roomy : n*s.L<t
  price : n*(s.ca+s.cb)<t
  large : s.b<t
  total : n<t

theorem adequate (s : Spec) {m n : ℕ} (h : n≤m) : Enough s n (limit s m) := by
  have a := Nat.mul_le_mul h (show s.L≤s.L+s.ca+s.cb+1 by omega)
  have b := Nat.mul_le_mul h (show s.ca+s.cb≤s.L+s.ca+s.cb+1 by omega)
  have c := Nat.mul_le_mul h (show 1≤s.L+s.ca+s.cb+1 by omega)
  rw [mul_one] at c
  unfold limit
  constructor <;> omega

variable {s : Spec} {m n t : ℕ}

theorem Enough.lower (e : Enough s m t) (h : n≤m) : Enough s n t :=
  ⟨(Nat.mul_le_mul_right _ h).trans_lt e.roomy,
   (Nat.mul_le_mul_right _ h).trans_lt e.price,e.large,h.trans_lt e.total⟩

theorem bill {f : Fin n → ℕ} (e : Enough s n t)
    (h : ∀ i,f i≤s.ca+s.cb) : (∑ i,f i)<t :=
  calc
    _ ≤ ∑ _i : Fin n,(s.ca+s.cb) := sum_le_sum fun i _ => h i
    _ = n*(s.ca+s.cb) := by simp
    _ < t := e.price

theorem feeBound (s : Spec) (k : ℕ) : s.fee k ≤ s.ca+s.cb := by
  change (if k=s.a then s.ca else s.cb) ≤ _
  split <;> omega

def slot (s : Spec) (i : Fin n) := i.val*s.L

theorem slot_fit (e : Enough s n t) (i : Fin n) {k : ℕ} (a : s.size k) :
    k ∣ slot s i ∧ slot s i+k ≤ t := by
  have d : k∣s.L := by
    rcases a with rfl | rfl
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_lcm_right _ _
  exact ⟨dvd_mul_of_dvd_right d _,calc
    _ ≤ i.val*s.L+s.L := Nat.add_le_add_left (Nat.le_of_dvd s.L_pos d) _
    _ = (i.val+1)*s.L := (Nat.succ_mul _ _).symm
    _ ≤ n*s.L := Nat.mul_le_mul_right _ i.isLt
    _ ≤ t := e.roomy.le⟩

theorem small_size {k : ℕ} (h : s.size k) : k≤s.b := by
  rcases h with rfl|rfl
  · exact s.hab.le
  exact le_rfl

theorem slot_order {i j : Fin n} (e : i<j) {k : ℕ} (a : s.size k) :
    slot s i+k ≤ slot s j :=
  calc
    _ ≤ i.val*s.L+s.L := Nat.add_le_add_left ((small_size a).trans s.b_le) _
    _ = (i.val+1)*s.L := (Nat.succ_mul _ _).symm
    _ ≤ j.val*s.L := Nat.mul_le_mul_right _ e

theorem slot_apart {i j : Fin n} (e : i≠j) {k l : ℕ} (a : s.size k) (b : s.size l) :
    Apart (slot s i) k (slot s j) l := by
  rcases lt_or_gt_of_ne e with y|y
  · exact .inl (slot_order y a)
  exact .inr (slot_order y b)

theorem occupy {f : Fin n → ℕ} (e : Enough s n t)
    (h : ∀ i,f i≤s.b) : (∑ i,f i)≤t :=
  calc
    _ ≤ ∑ _i : Fin n,s.L := sum_le_sum fun i _ => (h i).trans s.b_le
    _ = n*s.L := by simp
    _ ≤ t := e.roomy.le

end
end Twin.Binary
