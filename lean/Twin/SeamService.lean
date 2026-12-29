import Twin.SeamMeet

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
namespace Joint
variable (h : Joint s L M n m)
variable (x : I → ℝ) (y : J → ℝ)
include h

theorem serve_left (e : I × Bool) :
    (merge L M n m).serveFrac (Sum.elim x y) (inL J e) =
      L.serveFrac x e+(if n≤L.atTime e then front M m y else 0) := by
  classical
  rw [serveFrac,Fintype.sum_sum_type]
  have b : (inL J e).1=Sum.inl e.1 := rfl
  have g (i) : (merge L M n m).size (.inl i)=L.size i := rfl
  rw [serveFrac,b]
  congr 1
  · simp only [left_at,Sum.inl.injEq,Sum.elim_inl,g]
  by_cases z : n≤L.atTime e <;> simp [h.first,z,front]

theorem serve_right (f : J × Bool) :
    (merge L M n m).serveFrac (Sum.elim x y) (inR I f) =
      (if M.atTime f<m then back L n x else 0)+M.serveFrac y f := by
  classical
  rw [serveFrac,Fintype.sum_sum_type]
  have b : (inR I f).1=Sum.inr f.1 := rfl
  have g (j) : (merge L M n m).size (.inr j)=M.size j := rfl
  rw [serveFrac,b]
  congr 1
  · by_cases z : M.atTime f<m <;> simp [h.last,z,back]
  simp only [h.right_at,Sum.inr.injEq,Sum.elim_inr,g]
end Joint

end
end Twin.Seam

