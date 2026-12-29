import Twin.SeamFirstFee

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

structure Joint (s : Spec) (L : Line I) (M : Line J) (n m : ℕ) : Prop where
  left : L.Word s
  right : M.Word s
  a : n ≤ Line.length I
  b : m ≤ Line.length J
  all_left : ∀ i,L.l i<n
  all_right : ∀ j,m≤M.r j

def earlier (n m t : ℕ) := if t<n then t else t+m
def laterAt (k n m t : ℕ) := if t<m then n+t else k+t
def merge (L : Line I) (M : Line J) (n m : ℕ) : Line (I⊕J) where
  atTime e := Sum.elim (fun i => earlier n m (L.atTime (i,e.2)))
    (fun j => laterAt (Line.length I) n m (M.atTime (j,e.2))) e.1
  size := Sum.elim L.size M.size

theorem count_length :
    Line.length (I⊕J)=Line.length I+Line.length J := by
  rw [Line.length,Line.length,Line.length,Fintype.card_sum,add_mul]

theorem earlier_inc {a b} : earlier n m a<earlier n m b ↔ a<b := by
  unfold earlier
  split_ifs <;> omega

theorem later_inc {a b k} (h : n≤k) :
    laterAt k n m a<laterAt k n m b ↔ a<b := by
  unfold laterAt
  split_ifs <;> omega

namespace Joint
variable (h : Joint s L M n m)
include h
theorem cross (e : I × Bool) (f : J × Bool) :
    earlier n m (L.atTime e) < laterAt (Line.length I) n m (M.atTime f) ↔
    L.atTime e<n ∨ m≤M.atTime f := by
  have := h.left.bound e
  have := h.a
  unfold earlier laterAt
  split_ifs <;> omega

theorem back_cross (e : I × Bool) (f : J × Bool) :
    laterAt (Line.length I) n m (M.atTime f) < earlier n m (L.atTime e) ↔
    n≤L.atTime e ∧ M.atTime f<m := by
  have := h.left.bound e
  have := h.a
  unfold earlier laterAt
  split_ifs <;> omega

theorem word : (merge L M n m).Word s := by
  constructor
  · rintro (i|j)
    · exact earlier_inc.mpr (h.left.order i)
    exact (later_inc h.a).mpr (h.right.order j)
  · rintro ⟨i|j,t⟩ <;> rw [count_length]
    · have := h.b
      have := h.left.bound (i,t)
      simp only [merge,Sum.elim_inl,earlier]
      split <;> omega
    have := h.a
    have := h.right.bound (j,t)
    simp only [merge,Sum.elim_inr,laterAt]
    split <;> omega
  · rintro ⟨i|i,t⟩ ⟨j|j,u⟩ g
    · have e : (i,t)=(j,u) := h.left.unique <| (show StrictMono (earlier n m)
        from fun _ _ e => earlier_inc.mpr e).injective g
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    · have := h.cross (i,t) (j,u)
      have := h.back_cross (i,t) (j,u)
      simp only [merge,Sum.elim_inl,Sum.elim_inr] at g
      omega
    · have := h.cross (j,u) (i,t)
      have := h.back_cross (j,u) (i,t)
      simp only [merge,Sum.elim_inl,Sum.elim_inr] at g
      omega
    have e : (i,t)=(j,u) := h.right.unique <| (show StrictMono (laterAt (Line.length I) n m)
      from fun _ _ e => (later_inc h.a).mpr e).injective g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  rintro (i|j)
  · exact h.left.sizes i
  exact h.right.sizes j
end Joint

end
end Twin.Seam
