import Twin.RaysSquare

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
namespace Make
variable {s : Spec} {v : ℕ} (G : Source v)

variable (A : Start.Setup s (2*mass G))
theorem full (co : Nat.Coprime s.a s.b) :
    let C := cap G s
    let L := path G A
    let Z := price G A
    let w := (result G A co).proper
    let B := L.budget s Z
    let y := fun i => (parts G A i:ℝ)
    let M := quadratic s*(mass G)^2
    let P := ∃ x,sat G x
    C=(3*(2*mass G)+4)*s.L ∧ Z=U G s*s.ca+V G s*s.cb ∧
    w.input.len≤2*M ∧ Z≤M*max s.ca s.cb ∧ B+gap s≤2*M*max s.ca s.cb ∧
    w.input.Twice s ∧ L.opt s (L.LP C) Z y ∧ L.opt s (L.forcedLP C) Z y ∧
    Outcome.realizes w C (B+gap s) ∧ (P → Outcome.realizes w C B) ∧
    (∀ z,L.PathYes s C z ↔ z≤Z ∧ (P ∨ z+gap s≤Z)) ∧
    (∀ b D,(w.input.CacheYes s b C D ↔ B≤D ∧ (P ∨ B+gap s≤D)) ∧
      (w.input.Static s b C D ↔ B≤D ∧ (P ∨ B+gap s≤D))) := by
  have h := result G A co
  have m := h.bounded ((card G s).le.trans (square G s))
  exact ⟨rfl,bill G A,m.1,m.2.1,m.2.2,h.twice,h.opt,h.forced,h.fallback,h.fixed,h.path,
    fun b D => ⟨h.cache b D,h.static b D⟩⟩

theorem threshold (co : Nat.Coprime s.a s.b) :
    let w := (result G A co).proper
    let B := (path G A).budget s (price G A)
    ((path G A).PathYes s (cap G s) (price G A) ↔ ∃ x,sat G x) ∧
    ∀ b,(w.input.CacheYes s b (cap G s) B ↔ ∃ x,sat G x) ∧
        (w.input.Static s b (cap G s) B ↔ ∃ x,sat G x) := (result G A co).reduction

theorem three (co : Nat.Coprime s.a s.b) :
    let w := (result G A co).proper
    let B := (path G A).budget s (price G A)
    Outcome.realizes w (cap G s) (B+s.ca) ∧
    Outcome.realizes w (cap G s) (B+s.cb) ∧
    (s.x≠s.y → Outcome.realizes w (cap G s) (B+change s)) := by
  have h := result G A co
  obtain ⟨a,b,l⟩ := nearby G A co
  exact ⟨h.realize a,h.realize b,fun n => h.realize (l n)⟩

end Make

end

end Twin.Rays
