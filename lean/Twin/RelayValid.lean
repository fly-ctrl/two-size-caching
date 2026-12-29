import Twin.RelayData

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {s : Spec} {v : ℕ}

def Has {k} (A : Block s k) := ∀ t,present s ((A.out t).print s (k+3)).raw

theorem Has.left {k} {A : Block s k} (h : Has A) (B : Block s k) :
    Has (B.seq A) := by
  intro t
  obtain ⟨⟨i,u⟩,⟨j,y⟩⟩ := h (t+B.duration)
  exact ⟨⟨.inr i,u⟩,⟨.inr j,y⟩⟩

theorem Has.earlier {A : Block s (Cols v)} (h : Has A) (σ : Bool) (es : List (Triple v)) :
    Has (Capsule.line s σ es A) := by
  induction es with
  | nil => exact h
  | cons e es ih => exact ih.left _

theorem last_pair (s : Spec) (v : ℕ) : Has (Capsule.tail s v) := by
  have a := Nat.mul_pos (show 0<2 by decide) s.m_pos
  have b : 0<Capsule.final v (tag v 2)*pieces s false := by
    rw [Capsule.final,weight_tag,if_pos rfl]
    exact Nat.mul_pos (by decide) s.h_pos
  intro t
  exact ⟨⟨.inl ⟨tag v 0,⟨0,a⟩⟩,rfl⟩,⟨.inr ⟨tag v 2,⟨0,b⟩⟩,rfl⟩⟩

theorem pair (s : Spec) (F : Formula v) : present s (circuit s F).path :=
  ((((last_pair s v).earlier true F.pos).earlier false F.neg).left (Capsule.head s v)) 0

theorem cap (s : Spec) (v : ℕ) : s.b≤capacity s v :=
  s.b_le.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem path_iff (s : Spec) (g : Source v) :
    flow s (pathFile s g).code ↔ (circuit s (CNF.build g)).path.PathYes s
      (capacity s (2*mass g)) (target s (CNF.build g)) :=
  flow_iff _ _ (circuit s (CNF.build g)).valid (pair _ _) (cap _ _)

end
end Twin.Relay

