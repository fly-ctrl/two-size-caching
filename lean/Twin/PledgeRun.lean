import Twin.PledgeChain

namespace Twin.Pledge
open Finset Capsule Row
section

open Line Poly
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J} {p : I ≃ J}
    {s : Spec} {Z C : ℕ} {w : L.Word s} {q : I → Bool} {d : I → ℕ}

def executes (w : L.Word s) (C : ℕ) (q : I → Bool) (d : I → ℕ) :=
  ∀ b,w.input.Run b C (L.retain q) ∧ w.input.Places b (L.retain q) C d

theorem stable (u : executes w C q d) : L.Fits q C ∧ L.Fixed q C d := by
  have f := u false
  have a := w.project f.1
  rw [w.hits_retain] at a
  have g (t : Fin w.input.len) (i : I) (e : q i=true) (l : L.l i≤t.val) (r : t.val<L.r i) :
      w.input.needs false (L.retain q) t i :=
    .inr (by rw [retain,if_pos ⟨Nat.lt_succ_of_le l,r⟩,e])
  refine ⟨(w.optional_iff q).mp a,fun i h =>
    f.2.1 _ _ (g (w.slot (i,false)) i h le_rfl (w.order i)),?_⟩
  intro i j h x y l r
  rcases le_total (L.l i) (L.l j) with m|m
  · exact f.2.2 (w.slot (j,false)) i j h (g _ i x m r) (g _ j y le_rfl (w.order j))
  exact f.2.2 (w.slot (i,false)) i j h (g _ i x le_rfl (w.order i)) (g _ j y m l)

theorem at_cost (u : executes w C q d) (z : Z≤L.allFees s) (e : L.value s q + s.ca=Z) :
    w.input.cost s (L.retain q)=L.budget s Z+s.ca := by
  have h := w.bill (u true).1
  rw [w.hits_retain] at h
  unfold Line.budget
  omega

theorem upper {x} (h : L.opt s (L.LP C) Z x) (a : L.Word s) : Z≤L.allFees s := by
  have f : (Z:ℝ) ≤ L.allFees s := by
    rw [← h.2.1]
    unfold Line.profit Line.allFees
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro i _
    have t := Nat.cast_pos (α:=ℝ) |>.mpr (s.pos (a.sizes i))
    rw [div_le_iff₀ t,mul_comm ((s.fee (L.size i)):ℝ)]
    exact mul_le_mul_of_nonneg_right (h.1.1.1 i).2 (Nat.cast_nonneg _)
  exact_mod_cast f

end
end Twin.Pledge
