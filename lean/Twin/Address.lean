import Twin.CellHistory
import Twin.Reach
import Twin.Smallest

namespace Twin
namespace Net

variable {n k w t u v : ℕ} {s : Spec} {N M : Net} {p : N.Pick} {q : M.Pick}
variable {A B D E : Fin k ↪o Fin n}

def Clear (i j : Job) (r l : ℕ × ℕ) :=
  r.1 ≠ l.1 ∨ Apart r.2 i.d l.2 j.d ∨ i.before j ∨ j.before i

theorem Clear.symm {i j : Job} {r l : ℕ × ℕ} (h : Clear i j r l) : Clear j i l r := by
  rcases h with a|a|a
  · exact Or.inl (Ne.symm a)
  · exact Or.inr (Or.inl a.symm)
  exact Or.inr (Or.inr a.symm)

def ValidSlot (s : Spec) (A B : Fin k ↪o Fin n) (u v : ℕ) (e : Job) (x : ℕ × ℕ) :=
  (e.d ∣ x.2 ∧ x.2+e.d ≤ s.L) ∧
    ∃ z : Fin k, x.1 = z.val ∧ (e.l = u → (A z).val+1 ≤ e.i) ∧ (e.r = v → e.j ≤ (B z).val+1)

structure Placed (s : Spec) (A B : Fin k ↪o Fin n) (u v : ℕ) (N : Net)
    (p : N.Pick) (x : N.Id → ℕ × ℕ) : Prop where
  valid : ∀ i, p i = true → ValidSlot s A B u v (N.job i) (x i)
  clear : ∀ i j, i ≠ j → p i = true → p j = true → Clear (N.job i) (N.job j) (x i) (x j)

def address (s : Spec) (x : ℕ × ℕ) := x.1*s.L+x.2

theorem lower_band {x y : ℕ × ℕ} {d : ℕ} (a : x.2+d ≤ s.L) (e : x.1 < y.1) :
    address s x + d ≤ address s y := by
  have u := Nat.mul_le_mul_right s.L e
  rw [Nat.succ_mul] at u
  unfold address
  omega

theorem Placed.fixed {x} (h : Placed s A B 0 v N p x) (o : N.Ordered s w v) :
    (N.splitLine w).Fixed p (k*s.L) (address s ∘ x) := by
  constructor
  · intro i hi
    obtain ⟨⟨d,f⟩,z,e,_⟩ := h.valid i hi
    change (N.job i).d ∣ address s (x i) ∧ address s (x i) + (N.job i).d ≤ k*s.L
    have le : (N.job i).d ∣ s.L := by
      rcases o.sizes i with a|a
      · rw [a]; exact Nat.dvd_lcm_left _ _
      rw [a]; exact Nat.dvd_lcm_right _ _
    refine ⟨dvd_add (dvd_mul_of_dvd_right le _) d,?_⟩
    have s1 := Nat.mul_le_mul_right s.L z.isLt
    rw [Nat.succ_mul] at s1
    unfold address
    rw [e]
    omega
  · intro i j ne hi hj a b
    change Apart (address s (x i)) (N.job i).d (address s (x j)) (N.job j).d
    rcases lt_trichotomy (x i).1 (x j).1 with lt|eq|lt
    · exact Or.inl (lower_band (h.valid i hi).1.2 lt)
    · rcases ((h.clear i j ne hi hj).resolve_left (not_not.mpr eq)) with t|t|t
      · unfold address Apart
        rw [eq]
        unfold Apart at t
        omega
      · exact (t.disjoint ((o.cross j i).mp b)).elim
      exact (t.disjoint ((o.cross i j).mp a)).elim
    exact Or.inr (lower_band (h.valid j hj).1.2 lt)

end Net
end Twin
