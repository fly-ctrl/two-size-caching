import Twin.RaysFlip

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Swap
variable {s : Spec} {v : ℕ} {x y : Bits v} {i : Fin v} {p : Fin 3} {σ : Bool}
    {e : Triple v} {U : Panel v}

theorem Flip.lift (co : Nat.Coprime s.a s.b) (r : Flip x y (e 0)) (q : polarity s σ)
    (a : Capsule.advance true U (grid s x (chosen σ))) :
    Carry (test s σ true e 0) (capacity s v) U (grid s y (chosen σ)) (change s) := by
  have f := grid_ok s x (chosen σ)
  have g := grid_ok s y (chosen σ)
  have c : grid s x (chosen σ) (side (e 0) σ)≠2*s.L ∨
      grid s x (chosen σ) (tag v 0)≠2*s.L := by
    have z := s.L_pos
    cases σ
    · left
      rw [grid,weight_side,if_pos r.low,one_mul]
      omega
    right
    rw [grid,weight_tag,if_neg (by decide),one_mul]
    omega
  obtain ⟨F,d⟩ := Switch.debit c
  have j := free (wash_plan f a (s.h-1))
  have k := free (spread g (.refl _) false)
  have w := j.seq (((r.flow q).plan co d f g).seq k)
  rw [zero_add,add_zero] at w
  exact w

theorem Flip.clause (co : Nat.Coprime s.a s.b) (r : Flip x y (e 0)) (q : polarity s σ)
    (b : σ=true → e 1=e 0) (a : Capsule.advance true U (grid s x (chosen σ))) :
    Carry (Capsule.clause s σ e) (capacity s v) U (grid s y (chosen σ)) (change s) := by
  have m := test_plan (.refl (grid s y (chosen σ))) σ e 1
  have n := test_plan (.refl (grid s y (chosen σ))) σ e 2
  have j : debit σ y e (chosen σ) 1=0 := by
    cases σ
    · simp [debit,chosen]
    simp [debit,b rfl,r.high]
  have k : debit σ y e (chosen σ) 2=0 := by cases σ <;> simp [debit,chosen]
  rw [j] at m
  rw [k] at n
  exact (r.lift co q a).seq (free (m.seq n))

end Swap

end

end Twin.Rays
