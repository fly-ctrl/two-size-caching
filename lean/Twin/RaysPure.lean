import Twin.RaysSplit

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {n C D e f : ℕ} {V U : Row n}
    {z c : Bool} {W : Row n}

theorem pure (h : Walk (Plain.slab s c z W) C V U e f D)
    (a : s.L∣C) (g : D<limit s) : D=0 := by
  obtain ⟨t,p,q,_⟩ := h
  let d := each s c
  have l : d∣C := by
    apply dvd_trans _ a
    cases c
    · exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_lcm_left _ _
  have u : limit s≤d*s.time d := by
    cases c
    · simpa [d,each] using bound_large s
    simpa [d,each] using bound_small s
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
  have m := (Nat.dvd_add_right w).mp b
  exact Nat.eq_zero_of_dvd_of_lt m (g.trans_le u)

theorem flush_zero (h : Walk (flush s n z) C V U e f D)
    (a : s.L∣C) (g : D<limit s) : D=0 := by
  obtain ⟨_,_,_,_,l,m,r⟩ := h.split
  have := pure m a (by omega)
  have := pure r a (by omega)
  omega

theorem wash_zero {k} (h : Walk (wash s n z k) C V U e f D)
    (a : s.L∣C) (g : D<limit s) : D=0 := by
  induction k generalizing U f D with
  | zero => exact flush_zero h a g
  | succ k ih =>
    rw [wash] at h
    obtain ⟨_,_,_,_,l,m,r⟩ := h.split
    have := ih m (by omega)
    have := flush_zero r a (by omega)
    omega

theorem tail_zero {v} {V U : Panel v}
    (h : Walk (tail s v) (capacity s v) V U e f D) (g : D<limit s) : D=0 := by
  obtain ⟨_,_,_,_,l,m,r⟩ := h.split
  have d : s.L∣capacity s v := dvd_mul_left _ _
  have := pure m d (by omega)
  have := pure r d (by omega)
  omega

end Twin.Rays
