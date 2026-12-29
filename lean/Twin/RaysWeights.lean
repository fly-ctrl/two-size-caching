import Twin.RaysVolumes

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem weighted (h : L.Word s) (d : pays s r) (U V) (g) :
    (minimum s r:ℝ)*((aim s U V:ℝ)-L.profit s g) =
      (wage s r:ℝ)*room L s U V g+(change s:ℝ)*count L s r U V g := by
  have v : (change s:ℝ) + (high r s.a s.b:ℝ)*(wage s r:ℝ) =
      (minimum s r:ℝ)*(high r s.ca s.cb:ℝ) := by exact_mod_cast d.amount
  rw [coins h,room,equal h,show (change s:ℝ)=_ from eq_sub_of_add_eq v]
  cases r <;> simp only [aim,count,high,minimum,low,wage,complete,Bool.false_eq_true,
    ↓reduceIte,Nat.cast_add,Nat.cast_mul] <;> ring

theorem perByte (h : L.Word s) (d : s.x=s.y) (U V) (g) :
    (s.a:ℝ)*((aim s U V:ℝ)-L.profit s g)=(s.ca:ℝ)*room L s U V g := by
  have v : (s.b:ℝ)*(s.ca:ℝ)=(s.a:ℝ)*(s.cb:ℝ) := by
    rw [Spec.x,Spec.y] at d
    exact_mod_cast d
  rw [coins h,room,equal h]
  simp only [aim,complete,Nat.cast_add,Nat.cast_mul]
  have e := congrArg (fun u => ((V:ℝ)-hits L s.b g)*u) v
  linarith only [e]

theorem sale (h : Alike s t) (d : pays s r) : pays t r := by
  have := h.ab
  have := h.ba
  cases r <;> simp only [pays,Bool.false_eq_true,↓reduceIte] at d ⊢ <;> omega

end Axis

end

end Twin.Rays
