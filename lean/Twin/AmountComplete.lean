import Twin.AmountFixed

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

open Output
variable {k : Kit s}

theorem verified (a : universal k) (G : Capsule.CNF.Source v) :
    let Z := Output.target k G
    let L := Output.word k G Z
    let y := fun i => (Output.vector k G Z i:ℝ)
    let w := (displayed a G).optimal.word
    let P := ∃ x,Capsule.CNF.sat G x
    let C := k.cap G
    let F := 2*L.allFees s
    let b := Output.factor k*(Capsule.CNF.mass G+k.n)^2
    w.input.Twice s ∧ w.input.len≤2*b ∧ Z≤b ∧
    L.opt s (L.LP C) Z y ∧ L.opt s (L.forcedLP C) Z y ∧
    (∀ z,(found L s C z ↔ rule s P Z z) ∧ (stable L s C z ↔ rule s P Z z) ∧
         (holds L s C z ↔ rule s P Z z)) ∧
    (∀ f B,(hitBill w.input s f C B ↔ chargeRule L s P Z B) ∧
           (stayBill w.input s f C B ↔ chargeRule L s P Z B) ∧
           (Outcome.realizes w C B ↔ chargeRule L s P Z B)) ∧
    (L.PathYes s C Z ↔ P) ∧
    (∀ f,(w.input.CacheYes s f C (L.budget s Z) ↔ P) ∧
         (w.input.Static s f C (L.budget s Z) ↔ P)) ∧
    ((counted (found L s C) Z).card%2=1 ↔ P) ∧
    ((counted (stable L s C) Z).card%2=1 ↔ P) ∧
    ∀ f, ((counted (hitBill w.input s f C) F).card%2=1 ↔ P) ∧
         ((counted (stayBill w.input s f C) F).card%2=1 ↔ P) := by
  have e := displayed a G
  have q := bounded a G
  exact ⟨e.optimal.word.input_twice,q.2.2,q.2.1,e.optimal.upper,
    Mist.vertex_under e.optimal.word e.optimal.valid e.optimal.upper,
    e.amounts,e.payments,e.threshold,e.cache_top,Output.odd a G⟩

theorem fixed (s : Spec) :
    ∃ k : Kit s,universal k ∧ ∀ {v} (G : Capsule.CNF.Source v),
      let Z := Output.target k G
      Exact (∃ x,Capsule.CNF.sat G x) s (Output.word k G Z) (k.cap G) Z
        (fun i => (Output.vector k G Z i:ℝ)) ∧
      Fintype.card (Output.Id k G Z)≤Output.factor k*(Capsule.CNF.mass G+k.n)^2 := by
  obtain ⟨k,a⟩ := constant s
  exact ⟨k,a,fun G => ⟨displayed a G,(bounded a G).1⟩⟩

end
end Twin.Amount

