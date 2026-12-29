import Twin.RaysExchange

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Swap
variable {s : Spec} {v : ℕ} {x y : Bits v} {i : Fin v} {p : Fin 3} {σ : Bool}
    {e : Triple v} {U : Panel v}

structure Flip (x y : Bits v) (i : Fin v) : Prop where
  fst : i.val=0
  low : x i=false
  high : y i=true
  keep : ∀ j,j≠i → x j=y j

def chosen (σ : Bool) : Fin 3 := if σ then 1 else 0
def polarity (s : Spec) (σ : Bool) := if σ then s.x<s.y else s.y<s.x

theorem Flip.flow (r : Flip x y i) (q : polarity s σ) :
    Switch s {side i σ,tag v 0} (grid s x p) (grid s y p) (side i false) (side i true) := by
  have l := (side_lt i false 0).ne
  have h := (side_lt i true 0).ne
  have d : side i false≠side i true := by simp [side,Fin.ext_iff]
  refine ⟨by simp [side,r.fst],by simp [side,r.fst],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [grid,weight_side,r.low]
  · simp [grid,weight_side,r.low]
  · simp [grid,weight_side,r.high]
  · simp [grid,weight_side,r.high]
  · intro j a b
    unfold grid weight
    split
    next k =>
      have e : (⟨j.val/2,k⟩ : Fin v)≠i := by
        have := r.fst
        simp only [Ne,Fin.ext_iff,side,Bool.false_eq_true,↓reduceIte] at a b ⊢
        omega
      rw [r.keep _ e]
    rfl
  · intro t
    cases σ <;> simp [polarity,Mix.mid,l,h,d,Ne.symm d] at q ⊢ <;> exact q
  · intro t
    cases σ <;> simp [polarity,Mix.last,l,d] at q ⊢ <;> omega
  · intro t
    cases σ <;> simp [polarity,Mix.last,h,Ne.symm d] at q ⊢ <;> omega

end Swap

end

end Twin.Rays
