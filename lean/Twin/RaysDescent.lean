import Twin.RaysCount

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {v : ℕ} {V W U : Panel v} {σ : Bool} {p : Triple v} {A : Block s (Cols v)}

theorem one {z j f D} (ne : s.x≠s.y) (a : Filled s V)
    (u : Walk (test s σ z p j) (capacity s v) V U 0 f D) (b : Safe s D (capacity s v)) :
    (D=0 ∨ base s≤D) ∧ f=0 ∧ Filled s U ∧ Floors s V U := by
  have d : s.L∣capacity s v := dvd_mul_left _ _
  obtain ⟨M,g,x,q,k,l,r⟩ := u.split
  have := wash_zero l d (b.short.part (by omega))
  subst x
  obtain ⟨h,rfl⟩ := l.packed
  obtain ⟨W,o,y,z',k',l',r'⟩ := r.split
  have := empty r' d (b.short.part (by omega))
  subst z'
  obtain ⟨lo,hi⟩ := loose ne d l' (by rwa [show y=D by omega])
  have done : f=0 := by
    obtain ⟨t,m,c,_,_,i⟩ := r'
    have h0 := c.tight ((plain s (Cols v) false false).good t)
    have := (plain s (Cols v) false false).positive
    rw [i,h0.full _ (by omega) (by omega),Nat.sub_self]
  obtain ⟨t,m,c,x,w,_⟩ := r'
  have h0 := c.tight ((plain s (Cols v) false false).good t)
  change (Plain.set s false false (wide (Cols v)) t).net.Pick at m
  have eq : U=(Plain.set s false false (wide (Cols v)) t).row m :=
    pre_ext fun r => (w r).symm.trans (Plain.stops _ _ _ _ _ _ _)
  have j0 : ∀ r,pre U r≤pre W r+o := by
    intro i
    rw [eq,← Plain.starts _ _ _ _ _ _ _ (.inl rfl)]
    exact x i
  refine ⟨by omega,done,?_,?_⟩
  · rw [eq]
    refine ⟨?_,Plain.upper _ _ _ _ _ _,fun i => (Plain.set _ _ _ _ _).row_dvd m i⟩
    have y := h0.full t le_rfl (Nat.lt_add_of_pos_right (Plain.takes s false))
    change (Plain.set s false false (wide (Cols v)) t).net.level m t=_ at y
    rw [Bundle.level] at y
    simpa [Plain.set,Plain.takes] using y
  intro r lt k g
  cases k with
  | zero => simp at g
  | succ k =>
    rw [Nat.succ_mul] at g ⊢
    have f := filter_drop a h (.inr (by unfold Cols;omega) : paths _ _ r)
      (dvd_mul_left s.L k) g
    exact (j0 r).trans_lt (hi r _ (dvd_mul_of_dvd_right (Nat.dvd_lcm_left ..) _) f)

end Border

end

end Twin.Rays
