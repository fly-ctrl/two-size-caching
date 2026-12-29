import Twin.SeamPresent

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
variable {p : I → Bool} {a : I → ℕ} {i j : I} {e : I × Bool}
open Classical

theorem region (d : Physical L p C a) (l : ℕ) (g : l≤C) (P : I → Prop) [DecidablePred P]
    (o : ∀ i,P i → l≤a i)
    (k : ∀ i j,i≠j → P i → P j → Apart (a i) (L.size i) (a j) (L.size j)) :
    (∑ i,if P i then L.size i else 0)+l ≤ C := by
  let S := univ.filter P
  let R := fun i => Ico (a i) (a i + L.size i)
  have m : (S : Set I).PairwiseDisjoint R := by
    intro i b j c ne
    have q := k i j ne (mem_filter.mp b).2 (mem_filter.mp c).2
    rw [Function.onFun,Finset.disjoint_left]
    intro u x y
    have := mem_Ico.mp x
    have := mem_Ico.mp y
    unfold Apart at q
    omega
  have sub : S.biUnion R ⊆ Ico l C := by
    intro u e
    obtain ⟨i,b,v⟩ := mem_biUnion.mp e
    exact mem_Ico.mpr ⟨(o i (mem_filter.mp b).2).trans (mem_Ico.mp v).1,
      (mem_Ico.mp v).2.trans_le (d.cell i).2⟩
  have h := card_le_card sub
  rw [card_biUnion m,Nat.card_Ico] at h
  simp only [R,Nat.card_Ico,Nat.add_sub_cancel_left] at h
  rw [← sum_filter]
  exact (Nat.add_le_add_right h l).trans_eq (Nat.sub_add_cancel g)

theorem counted (d : Physical L p C a) (e : I × Bool) (l : ℕ) (g : l≤C)
    (o : ∀ i,atEvent L p e i → l≤a i) : L.service true p e+l≤C := by
  have u := region d l g (fun i => i=e.1 ∨ L.active (L.atTime e) i ∧ p i=true) o (d.free e)
  simpa only [service,true_and] using u

theorem Physical.valid (d : Physical L p C a) : L.Possible true p C :=
  fun e => counted d e 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem Physical.execute (d : Physical L p C a) (w : L.Word s) (b : Bool) :
    w.input.Run b C (L.retain p) ∧ w.input.Places b (L.retain p) C a := by
  refine ⟨w.inject ?_,d.places w b⟩
  cases b
  · exact Capsule.Board.weaker d.valid
  exact d.valid

end
end Twin.Seam
