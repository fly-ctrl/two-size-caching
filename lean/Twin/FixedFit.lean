import Twin.OfferLP

/-! Count the bytes in a time slice of any fixed allocation. -/
namespace Twin.Line
open Finset

variable {I : Type} [Fintype I] {L : Line I} {p : I → Bool} {C : ℕ} {d : I → ℕ}

theorem Fixed.fits (a : L.Fixed p C d) : L.Fits p C := by
  intro t
  let U := univ.filter fun i => p i = true ∧ L.active t i
  let V := fun i => Ico (d i) (d i + L.size i)
  have chosen (i) (g : i ∈ U) := (mem_filter.mp g).2
  have h : (↑U : Set I).PairwiseDisjoint V := by
    intro i hi j hj ne
    obtain ⟨pi,li,ri⟩ := chosen i hi
    obtain ⟨pj,lj,rj⟩ := chosen j hj
    apply disjoint_left.mpr
    intro z x y
    have := a.2 i j ne pi pj (li.trans_lt rj) (lj.trans_lt ri)
    unfold Apart at this
    have := mem_Ico.mp x
    have := mem_Ico.mp y
    omega
  have sub : U.biUnion V ⊆ range C := by
    intro z x
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp x
    exact mem_range.mpr ((mem_Ico.mp e).2.trans_le (a.1 i (chosen i hi).1).2)
  have b := card_le_card sub
  rw [card_biUnion h,card_range] at b
  apply le_trans _ b
  unfold U
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  simp only [V,Nat.card_Ico,Nat.add_sub_cancel_left]
  split_ifs <;> simp_all only [le_refl] <;> grind

variable {s : Spec} (a : L.Word s)

def Fixed.layout (p : I → Bool) (d : I → ℕ) (C : ℕ) (i : I) :=
  if p i then d i else C

theorem Fixed.buffer (h : L.Fixed p C d) (dvd : ∀ u, s.size u → u ∣ C) :
    a.input.Places true (L.retain p) (C+s.b) (layout p d C) := by
  constructor
  · intro t i _
    change L.size i ∣ layout p d C i ∧ layout p d C i + L.size i ≤ C+s.b
    unfold layout
    split
    · next hi => exact ⟨(h.1 i hi).1,(h.1 i hi).2.trans (Nat.le_add_right _ _)⟩
    exact ⟨dvd _ (a.sizes i),Nat.add_le_add_left (s.small (a.sizes i)) _⟩
  intro t i j ne q z
  obtain ⟨x,xb⟩ := a.served q
  obtain ⟨y,yb⟩ := a.served z
  change Apart (layout p d C i) (L.size i) (layout p d C j) (L.size j)
  unfold layout
  split
  · next f =>
    split
    · next g => exact h.2 i j ne f g (shared a x y) (shared a y x)
    exact Or.inl (h.1 i f).2
  next f =>
    split
    · next g => exact Or.inr (h.1 j g).2
    next g =>
      have one := (a.twice t i).mpr (xb.resolve_left f).2
      have two := (a.twice t j).mpr (yb.resolve_left g).2
      exact False.elim (ne (one.symm.trans two))

end Twin.Line
