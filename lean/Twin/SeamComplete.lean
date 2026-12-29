import Twin.SeamSize

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Capsule.CNF Line

namespace Kit
variable {s : Spec} (k : Kit s) {v : ℕ} (G : Source v)

theorem full :
    let C := k.cap G
    let L := k.line G
    let Z := k.value G
    let w := (k.result G).proper
    let B := L.budget s Z
    let y := fun i => (k.shares G i:ℝ)
    let M := quadratic s k.T*(mass G+k.n)^2
    let P := ∃ x,sat G x
    C=(3*(2*(mass G+k.n))+4)*s.L ∧
    w.input.len≤2*M ∧ Z≤M*max s.ca s.cb ∧ B+Gap.least s≤2*M*max s.ca s.cb ∧
    w.input.Twice s ∧ L.opt s (L.LP C) Z y ∧ L.opt s (L.forcedLP C) Z y ∧
    Outcome.realizes w C (B+Gap.least s) ∧ (P → Outcome.realizes w C B) ∧
    (∀ z,L.PathYes s C z ↔ z≤Z ∧ (P ∨ z+Gap.least s≤Z)) ∧
    (∀ b D,(w.input.CacheYes s b C D ↔ B≤D ∧ (P ∨ B+Gap.least s≤D)) ∧
      (w.input.Static s b C D ↔ B≤D ∧ (P ∨ B+Gap.least s≤D))) := by
  have h := k.result G
  have m := h.bounded ((k.card G).trans (k.square G))
  exact ⟨k.capacity_eq G,m.1,m.2.1,m.2.2,h.twice,h.opt,h.forced,h.fallback,h.fixed,h.path,
    fun b D => ⟨h.cache b D,h.static b D⟩⟩

theorem exact_threshold :
    let w := (k.result G).proper
    let B := (k.line G).budget s (k.value G)
    ((k.line G).PathYes s (k.cap G) (k.value G) ↔ ∃ x,sat G x) ∧
    ∀ b,(w.input.CacheYes s b (k.cap G) B ↔ ∃ x,sat G x) ∧
        (w.input.Static s b (k.cap G) B ↔ ∃ x,sat G x) :=
  (k.result G).reduction

end Kit

/-- All finite data outside the reduction map depend solely on s. -/
theorem sharp (s : Spec) :
    ∃ k : Kit s,∀ {v} (G : Source v),
      Outcome (∃ x,sat G x) s (k.line G) (k.cap G) (k.value G) (fun i => (k.shares G i:ℝ)) ∧
      Fintype.card ((k.net (k.size G)).Id ⊕ (unitNet s (k.formula G)).Id)
        ≤ Kit.quadratic s k.T*(mass G+k.n)^2 := by
  obtain ⟨k⟩ := available s
  exact ⟨k,fun G => ⟨k.result G,(k.card G).trans (k.square G)⟩⟩

end
end Twin.Seam
