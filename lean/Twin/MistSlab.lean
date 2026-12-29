import Twin.MistBundle

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Slab
open Capsule.Plain
variable {n C : ℕ} {s : Spec} {c z : Bool} {t : ℕ} {V W : Row (n+3)}

structure Ready (s : Spec) (c : Bool) (C : ℕ) (W V : Row (n+3)) : Prop where
  total : (∑ i,V i)=C
  low : ∀ i,s.L ≤ V i
  high : ∀ i,V i ≤ W i*s.L
  fixed : ∀ i:Fin (n+3), n≤i.val → each s c ∣ V i

theorem Ready.supply (h : Ready s c C W V) (t z) :
    Within (Plain.set s c z W t) V := by
  constructor
  · intro i
    apply le_trans _ (h.low i)
    change each s c ≤ _
    cases c
    · exact s.b_le
    exact s.a_le
  intro i
  apply le_trans (h.high i)
  change _ ≤ each s c * (W i * pieces s c)
  rw [mul_left_comm,each_pieces]

variable (f : Vector (Plain.set s c z W t).net)

theorem entry (r) (e : r≤n) :
    incoming (Plain.set s c z W t).net f t r=measure (Plain.set s c z W t) f r := by
  rw [starts,measure]
  apply sum_congr rfl
  intro i _
  have a : move z i ≤ r ↔ i.val<r := by
    unfold move
    split <;> omega
  simp only [Plain.set,true_and,a]

theorem exit (r) :
    outgoing (Plain.set s c z W t).net f (t+s.time (each s c)) r=
    measure (Plain.set s c z W t) f r := by
  rw [stops,measure]
  simp only [Plain.set,true_and,Nat.succ_le_iff]

theorem Ready.rows (h : Ready s c C W V) (t z) :
    Mist.rows (Plain.set s c z W t).net (allot _ V) t (t+s.time (each s c)) n V V := by
  have b := h.supply t z
  refine ⟨?_,fun r e => (entry _ r e).trans (b.read r),fun r => (exit _ r).trans (b.read r)⟩
  intro r
  rw [b.starts]
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro i _
  simp only [Plain.set,true_and]
  split
  next e =>
    have m : i.val<r := by unfold move at e;split at e <;> omega
    rw [if_pos m]
  exact Nat.zero_le _

theorem Ready.full (h : Ready s c C W V) (t z) :
    Saturated (Plain.set s c z W t).net (allot _ V) C t (t+s.time (each s c)) := by
  have b := h.supply t z
  constructor
  · intro u e a
    rw [b.level]
    simp only [Plain.set,e,a,and_self,↓reduceIte,h.total]
  intro u e a r
  rw [b.starts,b.stops]
  simp [Plain.set,e.ne,a.ne']
end Slab

end
end Twin.Mist

