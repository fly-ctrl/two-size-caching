import Twin.MistPath

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

open Capsule.CNF
variable {v : ℕ} (G : Source v) (s : Spec)

theorem proved :
    let F := build G
    let A := circuit s F
    let K := capacity s (2*mass G)
    let Z := target s F
    let D := budget s F
    let y : Vector (A.out 0).N := fun i => (amounts s F i:ℝ)
    A.path.opt s (A.path.LP K) Z y ∧ A.path.opt s (A.path.forcedLP K) Z y ∧
    A.valid.input.Twice s ∧ A.valid.input.len=2*jobs s F ∧ A.realize K Z 1 ∧
    (∀ b,A.valid.input.Static s b K (D+s.ca)) ∧
    ((∃ x,sat G x) ↔ A.path.PathYes s K Z) ∧
    (∀ b,((∃ x,sat G x) ↔ A.valid.input.CacheYes s b K D) ∧
       ((∃ x,sat G x) ↔ A.valid.input.Static s b K D)) :=
  ⟨(both s (build G)).1,(both s (build G)).2,promise G s⟩

theorem unit12 :
    let s := Capsule.binary
    let F := build G
    let A := circuit s F
    let K := (3*(2*mass G)+4)*2
    let Z := target s F
    let D := budget s F
    let y : Vector (A.out 0).N := fun i => (amounts s F i:ℝ)
    A.path.opt s (A.path.LP K) Z y ∧ A.path.opt s (A.path.forcedLP K) Z y ∧
    A.valid.input.Twice s ∧ A.valid.input.len=2*jobs s F ∧ A.realize K Z 1 ∧
    (∀ b,A.valid.input.Static s b K (D+1)) ∧
    ((∃ x,sat G x) ↔ A.path.PathYes s K Z) ∧
    (∀ b,((∃ x,sat G x) ↔ A.valid.input.CacheYes s b K D) ∧
       ((∃ x,sat G x) ↔ A.valid.input.Static s b K D)) :=
  proved G Capsule.binary

end
end Twin.Mist

