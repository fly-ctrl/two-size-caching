import Twin.RaysRecorded

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {A B : Block s n} {V W U : Row n} {c z : Bool}

theorem flush_zero (h : Walk (flush s n z) C V U e f D)
    (a : s.L∣C) (g : small s D) : D=0 := by
  unfold small at g
  obtain ⟨_,_,_,_,l,m,r⟩ := h.split
  have := empty m a (by unfold small;omega)
  have := empty r a (by unfold small;omega)
  omega

theorem wash_zero {k} (h : Walk (wash s n z k) C V U e f D)
    (a : s.L∣C) (g : small s D) : D=0 := by
  unfold small at g
  induction k generalizing U f D with
  | zero => exact flush_zero h a g
  | succ k ih =>
    rw [wash] at h
    obtain ⟨_,_,_,_,l,m,r⟩ := h.split
    have := ih m (by omega)
    have := flush_zero r a (by unfold small;omega)
    omega

theorem tail_zero {v} {V U : Panel v}
    (h : Walk (tail s v) (capacity s v) V U e f D) (g : small s D) : D=0 := by
  unfold small at g
  obtain ⟨_,_,_,_,l,m,r⟩ := h.split
  have d : s.L∣capacity s v := dvd_mul_left _ _
  have := empty m d (by unfold small;omega)
  have := empty r d (by unfold small;omega)
  omega


theorem canonical (a : s.L∣C) : Records (rinse s n z) C 0 := by
  intro _ _ _ _ _ p q
  rw [wash_zero p a q]
  exact ⟨0,0,le_rfl,by simp [cost]⟩

theorem endBlock {v} (s : Spec) : Records (tail s v) (capacity s v) 0 := by
  intro _ _ _ _ _ p q
  rw [tail_zero p q]
  exact ⟨0,0,le_rfl,by simp [cost]⟩

end Border

end

end Twin.Rays
