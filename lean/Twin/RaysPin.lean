import Twin.RaysFactor

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

theorem lock {k a j b D : ℕ} (w : k+a < D)
    (h : D*j+(D+1)*b=D*k+(D+1)*a) : j=k ∧ b=a := by
  have e : D*(j+b)+b=D*(k+a)+a := by
    rw [mul_add,mul_add]
    simp only [add_mul,one_mul] at h
    omega
  have q : j+b=k+a := by
    rcases lt_trichotomy (j+b) (k+a) with l|l|l
    · have g := Nat.mul_le_mul_left D l
      rw [Nat.mul_succ] at g
      omega
    · exact l
    have g := Nat.mul_le_mul_left D l
    rw [Nat.mul_succ] at g
    omega
  rw [q] at e
  omega

def witness (L : Line I) (s : Spec) (r : Bool) (C U V j k : ℕ) :=
  ∃ p a,Physical L p C a ∧ volume L p+j=complete s U V ∧
    number L (high r s.a s.b) p+k=high r U V

def probe (s : Spec) (r : Bool) := premium s r (s.b+2+1) (s.b+1)

include reg d in
theorem pin {j k} (w : j+k<s.b+2) (h : plan L (probe s r) C (aim (probe s r) U V)
    ((s.b+2)*j+(s.b+2+1)*k)) : witness L s r C U V j k := by
  obtain ⟨p,a,q,l⟩ := h
  have g := fit (reg s (.self s)).word q
  have z := loss reg d g (s.b+2+1) (s.b+1)
  obtain ⟨f,c⟩ := lock w (Nat.add_left_cancel (z.trans l.symm))
  have e := natural reg d g
  unfold E at f
  unfold K at c
  exact ⟨p,a,q,by omega,by omega⟩

end Axis

end

end Twin.Rays
