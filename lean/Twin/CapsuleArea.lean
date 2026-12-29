import Twin.CapsuleLoan

namespace Twin.Capsule
open Finset Row

open Classical
variable {I : Type} [Fintype I] {W : Input I} {C : ℕ}
  {f : Bool} {x : Inventory I} {d : I → ℕ}

theorem counted (a : W.Places f x C d) (t : Fin W.len) :
    W.usage f x t ≤ C := by
  let S := univ.filter (W.needs f x t)
  let B := fun i => Ico (d i) (d i+W.size i)
  have masks : (S : Set I).PairwiseDisjoint B := by
    intro i v j w ne
    obtain ⟨_,b⟩ := mem_filter.mp (show i∈S from v)
    obtain ⟨_,c⟩ := mem_filter.mp (show j∈S from w)
    rw [Function.onFun,Finset.disjoint_left]
    intro u l r
    have := a.2 t i j ne b c
    unfold Apart at this
    have := mem_Ico.mp l
    have := mem_Ico.mp r
    omega
  have sub : S.biUnion B ⊆ range C := by
    intro i h
    obtain ⟨j,m,r⟩ := mem_biUnion.mp h
    exact mem_range.mpr ((mem_Ico.mp r).2.trans_le (a.1 t j (mem_filter.mp m).2).2)
  have e := card_le_card sub
  rw [card_biUnion masks,card_range] at e
  have l : W.usage f x t=∑ i∈S,W.size i := by
    unfold Input.usage S Input.needs
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> rfl
  rw [l]
  simpa [B] using e

namespace Board
variable {A : Board} {s : Spec} {w T : ℕ} {p : A.N.Pick} {home : A.N.Id → ℕ}
    (h : A.N.Good s w 0 T)

include h in
theorem possible (q : Stored A C p home) (f : Bool) :
    (A.print s w).raw.Possible f p C := by
  rintro ⟨j,b⟩
  refine le_trans ?_ (counted (places h q f) ((word h).slot (j,b)))
  unfold Line.service Input.usage
  let L := (A.print s w).raw
  apply sum_le_sum
  intro i _
  change (if (f=true ∧ i=j) ∨ (L.active (L.atTime (j,b)) i ∧ p i=true)
     then L.size i else 0) ≤ (if (f=true ∧ i=(word h).req ((word h).slot (j,b))) ∨
      L.retain p (L.atTime (j,b)+1) i=true then L.size i else 0)
  rw [Line.Word.req_slot]
  split
  next e =>
    refine le_of_eq (Eq.symm (if_pos (e.imp_right ?_)))
    intro u
    simp only [Line.retain]
    unfold Line.active at u
    split
    · exact u.2
    omega
  exact Nat.zero_le _
end Board

end Twin.Capsule
