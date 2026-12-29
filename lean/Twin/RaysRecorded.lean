import Twin.RaysSafe

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {A B : Block s n} {V W U : Row n} {c z : Bool}

def Records (A : Block s n) (C a : ℕ) :=
  ∀ {V W e f D},Walk A C V W e f D → small s D → form s D a

theorem Records.seq (p : Records A C a) (q : Records B C b) :
    Records (A.seq B) C (a+b) := by
  intro V U e f D w h
  obtain ⟨_,_,_,_,rfl,t,v⟩ := w.split
  exact (p t (h.part (by omega))).add (q v (h.part (by omega)))

theorem cut (p : Records A C a) (q : Records B C b)
    (w : Walk (A.seq B) C V U e f D) (h : Safe s D (a+b)) :
    ∃ W g d k, d+k=D ∧ Walk A C V W e g d ∧ Walk B C W U g f k ∧
      Safe s d a ∧ Safe s k b := by
  obtain ⟨X,g,l,r,u,t,v⟩ := w.split
  subst D
  have a := h.short
  exact ⟨_,_,_,_,rfl,t,v,h.split (p t (a.part (by omega))) (q v (a.part (by omega)))⟩

theorem empty {W : Row n} (h : Walk (Plain.slab s c z W) C V U e f D)
    (a : s.L∣C) (g : small s D) : D=0 := by
  obtain ⟨t,p,q,_⟩ := h
  let d := each s c
  have l : d∣C := by
    apply dvd_trans _ a
    cases c
    · exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_lcm_left _ _
  have u : D<d*s.time d := by
    apply lt_of_lt_of_le g
    have r : s.a≤d := by cases c;exact s.hab.le;exact le_rfl
    rw [mul_comm d]
    exact Nat.mul_le_mul (by unfold base Spec.time;split <;> omega) r
  have r := q.price
  rw [Nat.add_sub_cancel_left] at r
  have w : d*s.time d ∣ s.scale*((Plain.slab s c z W).out t).N.gain s p := by
    rw [← s.unit_price (each_size s c),netGain,Net.eval,mul_sum]
    apply Finset.dvd_sum
    intro i _
    split
    · exact dvd_refl _
    simp
  have b : d*s.time d ∣ (Plain.slab s c z W).duration*C := by
    rw [mul_comm d]
    exact Nat.mul_dvd_mul_left _ l
  rw [← r] at b
  exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right w).mp b) u

theorem slab (h : s.L∣C) (c z) (W : Row n) :
    Records (Plain.slab s c z W) C 0 := by
  intro _ _ _ _ _ p q
  exact ⟨0,0,le_rfl,by rw [empty p h q];simp [cost]⟩


end Border

end

end Twin.Rays
