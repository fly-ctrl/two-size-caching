import Twin.CapsuleSelect

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {σ z : Bool} {i : Fin v} {j : Fin 3}
    {V M U : Panel v}

def high (s : Spec) (i : Fin v) := 3*i.val*s.L+2*s.L
def value (s : Spec) (V : Panel v) : Bits v :=
  fun i => decide (high s i ≤ pre V (2*i.val+1))

def wrong (s : Spec) (σ : Bool) (i : Fin v) (V U : Panel v) :=
  if σ then pre V (2*i.val+1) < high s i else high s i ≤ pre U (2*i.val+1)

theorem wrong.focus {N W : Panel v} (g : wrong s σ i V U)
    (a : descent V N) (b : descent W U) : wrong s σ i N W := by
  have := a (2*i.val+1) (by omega)
  have := b (2*i.val+1) (by omega)
  cases σ <;> simp only [wrong,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem value_neg {x : Panel v} (h : descent U x)
    (g : value s x i≠false) : wrong s false i V U := by
  have m : high s i ≤ pre x (2*i.val+1) := of_decide_eq_true (Bool.eq_true_of_not_eq_false g)
  exact m.trans (h _ (by omega))

theorem value_pos {x : Panel v} (h : descent x V)
    (g : value s x i≠true) : wrong s true i V U := by
  have m : pre x (2*i.val+1) < high s i := lt_of_not_ge (fun k => g (decide_eq_true k))
  exact (h _ (by omega)).trans_lt m

theorem planted (h : Test s z (side i σ) (tag v j) V M U)
    (a : fixed s V) (b : fixed s U) (c : wrong s σ i V U) :
    Mix.stays s M U (side i σ) := by
  have f := h.internal a b
  have e := f i.val i.isLt.le
  have r := h.middle.high (side i false)
  cases σ
  · change high s i ≤ pre U (2*i.val+1) at c
    unfold high at c
    have l := h.gate.mono (2*i.val+1)
    change _ ∧ pre U (2*i.val+1) = pre M (2*i.val+1)
    rw [left_col M] at l ⊢
    omega
  change pre V (2*i.val+1) < high s i at c
  unfold high at c
  have d : pre M (2*i.val+1) ≤ 3*i.val*s.L + s.L :=
    h.down (.inr (by unfold Cols;omega)) (dvd_add (dvd_mul_left _ _) (dvd_refl _)) (by omega)
  have l := f (i.val+1) i.isLt
  have j' := b (i.val+1) i.isLt
  have k := h.middle.high (side i true)
  have q := l
  rw [right_col,Nat.mul_add,Nat.mul_one,Nat.add_mul] at q
  refine ⟨by omega,?_⟩
  rw [side]
  simp only [↓reduceIte]
  rw [show 2*i.val+1+1=2*(i.val+1) by omega,j',l]

end Twin.Capsule

