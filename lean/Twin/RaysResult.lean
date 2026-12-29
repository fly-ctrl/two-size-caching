import Twin.RaysInput

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

structure Result (P : Prop) (s : Spec) (L : Line I) (C Z : ℕ) (x : I → ℝ) : Prop where
  proper : L.Word s
  opt : L.opt s (L.LP C) Z x
  forced : L.opt s (L.forcedLP C) Z x
  default : plan L s C Z (gap s)
  success : P → plan L s C Z 0
  reject : ∀ p,L.Fits p C → L.value s p+gap s≤Z ∨ P

namespace Result
variable {P : Prop} {Z : ℕ} {x : I → ℝ} (h : Result P s L C Z x)
include h
theorem fees : Z≤L.allFees s := by
  have e := h.opt.2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← e,profit]
  unfold allFees
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have b : 0<(L.size i:ℝ) := Nat.cast_pos.mpr (s.pos (h.proper.sizes i))
  rw [div_le_iff₀ b,mul_comm (s.fee (L.size i):ℝ)]
  exact mul_le_mul_of_nonneg_right (h.opt.1.1.1 i).2 (Nat.cast_nonneg _)

theorem maxed (p) (a : L.Fits p C) :
    L.value s p ≤ Z ∧ (L.value s p+gap s≤Z ∨ P) := by
  have g := h.opt.2.2 _ ((L.binary p).mpr a)
  rw [h.proper.binary_profit,Nat.cast_le] at g
  exact ⟨g,h.reject p a⟩

theorem path (z) :
    L.PathYes s C z ↔ z≤Z ∧ (P ∨ z+gap s≤Z) := by
  constructor
  · rintro ⟨p,g,q⟩
    have x := h.maxed p g
    exact ⟨q.trans x.1,x.2.symm.imp_right (fun a => (Nat.add_le_add_right q _).trans a)⟩
  rintro ⟨a,b|b⟩
  · obtain ⟨p,_,q,l⟩ := h.success b
    exact ⟨p,fit h.proper q,by omega⟩
  obtain ⟨p,_,q,l⟩ := h.default
  exact ⟨p,fit h.proper q,by omega⟩

theorem cost (b : Bool) (y) (a : h.proper.input.Run b C y) :
    L.budget s Z≤h.proper.input.cost s y ∧
      (P ∨ L.budget s Z+gap s ≤ h.proper.input.cost s y) := by
  have e := h.proper.bill a
  have r := h.maxed _ ((h.proper.optional_iff _).mp (Capsule.Board.weaker (h.proper.project a)))
  unfold Line.budget
  have v := h.fees
  rcases r.2 with k|k
  · exact ⟨by omega,.inr (by omega)⟩
  exact ⟨by omega,.inl k⟩

theorem realize {k} (g : plan L s C Z k) : Seam.Outcome.realizes h.proper C (L.budget s Z+k) := by
  obtain ⟨p,d,e,v⟩ := g
  have q := e.execute h.proper
  refine ⟨_,_,q,?_⟩
  have a := h.proper.bill (q true).1
  rw [h.proper.hits_retain] at a
  have := h.fees
  unfold Line.budget
  omega

theorem fallback : Seam.Outcome.realizes h.proper C (L.budget s Z+gap s) :=
  h.realize h.default

theorem fixed (a : P) : Seam.Outcome.realizes h.proper C (L.budget s Z) :=
  h.realize (h.success a)

theorem allowed (B) (b : Bool) (a : L.budget s Z≤B ∧ (P ∨ L.budget s Z+gap s≤B)) :
    h.proper.input.Static s b C B := by
  rcases a with ⟨u,g|g⟩
  · obtain ⟨z,d,q,e⟩ := h.fixed g
    exact ⟨z,d,(q b).1,(q b).2,e.trans_le u⟩
  obtain ⟨z,d,q,e⟩ := h.fallback
  exact ⟨z,d,(q b).1,(q b).2,e.trans_le g⟩

theorem cache (b) (B) : h.proper.input.CacheYes s b C B ↔
    L.budget s Z≤B ∧ (P ∨ L.budget s Z+gap s≤B) := by
  constructor
  · rintro ⟨z,q,d⟩
    obtain ⟨a,f⟩ := h.cost b z q
    exact ⟨a.trans d,f.imp_right (fun t => t.trans d)⟩
  exact fun a => Input.weak _ (h.allowed B b a)

theorem static (b) (B) : h.proper.input.Static s b C B ↔
    L.budget s Z≤B ∧ (P ∨ L.budget s Z+gap s≤B) :=
  ⟨fun e => (h.cache b B).mp (Input.weak _ e),h.allowed B b⟩

theorem twice : h.proper.input.Twice s := h.proper.input_twice
end Result

end

end Twin.Rays
