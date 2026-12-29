import Twin.MistPile

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {n k : ℕ} (B : Bundle n) (V : Row n) (f : Vector B.net)

def pin := ∀ i : Fin n, ∀ j : Fin (B.num i),
  allot B V ⟨i,j⟩=0 ∨ allot B V ⟨i,j⟩=(B.task i).d → f ⟨i,j⟩=0

def measure (r : ℕ) := ∑ i:Fin n, if i.val<r then col B f i else 0

theorem next (i : Fin n) : measure B f (i.val+1)=measure B f i.val+col B f i := by
  have r : col B f i=∑ j,if j=i then col B f j else 0 := by simp
  unfold measure
  rw [r,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp
  have : j.val<i.val+1 ↔ j.val<i.val := by have := Fin.val_ne_of_ne h;omega
  simp [this,h]

variable {B V f}

theorem Within.read (h : Within B V) (r) : measure B (allot B V) r=pre V r := by
  simp only [measure,h.col,pre,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

theorem pin.nonzero (h : pin B V f) {i} {j : Fin (B.num i)} (e : f ⟨i,j⟩ ≠ 0) :
    piece (B.task i).d (V i) j.val≠0 ∧ piece (B.task i).d (V i) j.val≠(B.task i).d := by
  constructor
  · exact fun q => e (h i j (.inl (by simp only [allot,units,shares,q,Nat.cast_zero])))
  exact fun q => e (h i j (.inr (by simp only [allot,units,shares,q])))

theorem pin.zero (h : pin B V f) (g : ∀ i, (B.task i).d∣V i ∨ col B f i=0) : f=0 := by
  funext ⟨i,j⟩
  change f ⟨i,j⟩=0
  by_contra ne
  obtain ⟨a,b⟩ := h.nonzero ne
  rcases g i with m|m
  · exact b ((piece_exact m j.val).resolve_left a)
  have v : col B f i=f ⟨i,j⟩ := by
    unfold col
    refine sum_eq_single j ?_ (by simp)
    intro k _ e
    by_contra p
    obtain ⟨u,w⟩ := h.nonzero p
    exact e (Fin.ext (le_antisymm (one_piece u b) (one_piece a w)))
  exact ne (v.symm.trans m)

theorem pin.close (h : pin B V f) (g : ∀ i:Fin n,k≤i.val → (B.task i).d ∣ V i)
    (z : ∀ r,r≤k → measure B f r=0) : f=0 := by
  apply h.zero
  intro i
  rcases le_or_gt k i.val with e|e
  · exact .inl (g i e)
  right
  have m := next B f i
  rw [z _ e,z _ e.le,zero_add] at m
  exact m.symm

end
end Twin.Mist
