import Twin.RaysResult

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
namespace Make
variable {s : Spec} {v : ℕ} (G : Source v)

variable (A : Start.Setup s (2*mass G))

abbrev cap (s : Spec) := capacity s (2*mass G)
abbrev path := A.file (formula G)
abbrev price := A.height (formula G)
def parts : Start.Setup.Ix s (2*mass G) ⊕ (unitNet s (repeatAll s (formula G))).Id → ℕ :=
  Sum.elim A.path.size (startAmounts s (repeatAll s (formula G)) 0)

theorem result (co : Nat.Coprime s.a s.b) :
    Result (∃ x,sat G x) s (path G A) (cap G s) (price G A) (fun i => (parts G A i:ℝ)) := by
  have d := again s (front G)
  have u := A.opt _ d
  have a : (fun i => (parts G A i:ℝ))=A.point (formula G) := by
    funext i
    cases i with
    | inl i => simp only [parts,Start.Setup.point,Sum.elim_inl,Line.units,↓reduceIte]
    | inr i => rfl
  rw [a]
  refine ⟨A.proper _,u.1,u.2,A.complete co d (second _ (extra G)) (easy G s),?_,?_⟩
  · intro h
    obtain ⟨x,b,o⟩ := (source G).mp h
    exact A.yes _ d ⟨_,duplicate s b,o⟩
  exact fun p h => (A.force co _ p h).2.imp_right (source G).mpr

theorem nearby (co : Nat.Coprime s.a s.b) :
    plan (path G A) s (cap G s) (price G A) s.ca ∧
    plan (path G A) s (cap G s) (price G A) s.cb ∧
    (s.x≠s.y → plan (path G A) s (cap G s) (price G A) (change s)) := by
  have u := easy G s
  have d := again s (front G)
  have g := A.alternatives _ d (u.imp fun _ h => h.1)
  exact ⟨g true,g false,fun t => A.transfer co t d (second _ (extra G)) u⟩

end Make

end

end Twin.Rays
