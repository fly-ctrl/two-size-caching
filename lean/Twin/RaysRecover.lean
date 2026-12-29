import Twin.RaysMeter

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

open Capsule.CNF Make
variable (G : Source v) (A : Start.Setup s (2*CNF.mass G))

theorem recoverAll (co : Nat.Coprime s.a s.b) (d : pays s r) (p)
    (a : (Make.path G A).Fits p (cap G s))
    (g : E (Make.path G A) s (U G s) (V G s) p<s.a)
    (j : within s (Axis.high r s.a s.b * K (Make.path G A) s r (U G s) (V G s) p)) :
    ∃ x,sat G x := by
  let n := width s (repeatAll s (formula G))
  let t := meter s r n
  have e : Alike s t := shared d n
  let B := e.front A
  have w := safety d g j n
  have z := Axis.loss (region G A co) d a (Axis.high r s.a s.b) (n+s.L)
  have b : aim t (U G s) (V G s)=price G B := by
    rw [Make.bill]
    simp only [aim,U,V,Make.small,large,e.h,e.m,e.a]
  change (Make.path G A).value t p+_ = aim t (U G s) (V G s) at z
  rw [b] at z
  obtain ⟨m⟩ := e.word A (formula G)
  have k : Same (Make.path G A) (Make.path G B) := m
  have c := k.fits p a
  rw [← k.symm.value p] at z
  apply (Make.source G).mpr
  refine Board.read B (sale e d).ne _ c w ?_
  rw [← show price G B=B.height (formula G) from rfl,← z]
  exact (add_mul _ _ _).symm

end Border

end

end Twin.Rays
