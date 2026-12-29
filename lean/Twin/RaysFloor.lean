import Twin.RaysRead

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {V W U : Panel v}

/-- Track only which integer band boundaries each variable prefix reaches. -/
def Floors (s : Spec) (V U : Panel v) :=
  ∀ r, r≤2*v → ∀ k,pre V r < k*s.L → pre U r < k*s.L

theorem Floors.refl (s : Spec) (V : Panel v) : Floors s V V := fun _ _ _ h => h

theorem Floors.trans (a : Floors s V W) (b : Floors s W U) : Floors s V U :=
  fun r i k h => b r i k (a r i k h)

theorem Floors.mono (a : descent V U) : Floors s V U :=
  fun r i _ h => (a r i).trans_lt h

theorem Floors.lower (a : Floors s V U) (b : ∀ k,k≤v → 3*k*s.L≤pre U (2*k)) :
    ∀ k,k≤v → 3*k*s.L≤pre V (2*k) := by
  intro k e
  exact le_of_not_gt fun l => (b k e).not_gt (a (2*k) (by omega) (3*k) l)

theorem Floors.higher (a : Floors s V U)
    (b : ∀ k,k≤v → pre V (2*k)<3*k*s.L+s.L) :
    ∀ k,k≤v → pre U (2*k)<3*k*s.L+s.L := by
  intro k e
  have := b k e
  rw [← Nat.succ_mul] at this ⊢
  exact a _ (by omega) _ this

theorem Floors.focus {σ i} (g : wrong s σ i V U) {P Q}
    (a : Floors s V P) (b : Floors s Q U) : wrong s σ i P Q := by
  have u : high s i=(3*i.val+2)*s.L := (add_mul _ _ _).symm
  cases σ
  · change high s i ≤ pre U _ at g
    change high s i ≤ pre Q _
    rw [u] at g ⊢
    exact le_of_not_gt fun h => g.not_gt (b _ (by omega) _ h)
  change pre V _<high s i at g
  change pre P _<high s i
  rw [u] at g ⊢
  exact a _ (by omega) _ g

theorem stuck {i : Fin v} {j} {σ z}
    (g : Test s z (side i σ) (tag v j) V W U)
    (a : fixed s W) (b : fixed s U) (c : wrong s σ i V U) :
    Mix.stays s W U (side i σ) := by
  cases σ
  · change high s i ≤ pre U (2*i.val+1) at c
    unfold high at c
    have u := g.gate.mono (2*i.val+1)
    have k := g.middle.high (side i false)
    have p := a i.val i.isLt.le
    change _ ∧ pre U (2*i.val+1) = pre W (2*i.val+1)
    rw [left_col W] at u ⊢
    omega
  change pre V (2*i.val+1) < high s i at c
  unfold high at c
  have d : pre W (2*i.val+1) ≤ 3*i.val*s.L + s.L :=
    g.down (.inr (by unfold Cols;omega)) (dvd_add (dvd_mul_left _ _) (dvd_refl _)) (by omega)
  have r := a (i.val+1) i.isLt
  have m := b (i.val+1) i.isLt
  have k := g.middle.high (side i true)
  have q := r
  rw [right_col,Nat.mul_add,Nat.mul_one,Nat.add_mul] at q
  refine ⟨by omega,?_⟩
  rw [side]
  simp only [↓reduceIte]
  rw [show 2*i.val+1+1=2*(i.val+1) by omega,m,r]

end Twin.Rays
