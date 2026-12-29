import Twin.CapsulePrint

namespace Twin.Capsule
open Finset Row

namespace Test
variable {s : Spec} {v : ℕ} {z : Bool} {i j : Fin (Cols v)} {V M U : Panel v}
    (h : Test s z i j V M U)

include h
theorem middle : Filled s M := (wash_read h.rinse).1
theorem opening : descent V M := by
  intro r a
  exact (wash_read h.rinse).2 _ (.inr (by unfold Cols;omega))
theorem closing : descent M U := below_descend h.gate.mono
theorem next : descent V U := h.opening.trans h.closing
theorem internal (g : fixed s V) (k : fixed s U) :
    fixed s M := h.opening.fix h.closing g k

theorem down {t r : ℕ} (a : paths (Cols v) z r) (b : s.L∣t)
    (k : pre V r<t+s.L) : pre M r≤t := filter_drop h.left h.rinse a b k

theorem ban (a : i<j) (b : Mix.stays s M U i)
    (g : pre M (j.val+1) ≤ pre M j.val + 2*s.L)
    (q : pre M j.val+2*s.L ≤ pre U (j.val+1)) : False := by
  have k := h.gate.mono (j.val+1)
  apply Mix.conflict a h.gate b
  refine ⟨?_,by omega⟩
  rw [pre_step M] at g k
  omega
end Test

variable {s : Spec} {v : ℕ} {V M U : Panel v}
    {i : Fin (Cols v)} {z : Bool}

def base (s : Spec) (v : ℕ) := 3*v*s.L

theorem end_base (g : fixed s V) : pre V (2*v)=base s v := g v le_rfl

theorem cap_add (s : Spec) (v) : capacity s v=base s v+4*s.L := by
  unfold capacity base
  ring

theorem fewer {j : Fin 3} {d : ℕ}
    (h : Test s z i (tag v j) V M U)
    (a : i<tag v j) (b : Mix.stays s M U i)
    (g : pre M (2*v+j.val)≤d) :
    pre U (2*v+j.val+1)<d+2*s.L := by
  by_contra! u
  refine h.ban a b ?_ ?_
  · rw [pre_step]
    exact Nat.add_le_add_left (h.middle.high _) _
  exact (Nat.add_le_add_right g _).trans u

theorem sL (s : Spec) (v d : ℕ) : s.L∣ base s v + d*s.L :=
  dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

end Twin.Capsule
