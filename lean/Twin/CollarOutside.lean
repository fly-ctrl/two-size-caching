import Twin.CollarScale

namespace Twin.Collar
open Finset Direct

variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {k C : ℕ}
  {p : Obj I → Bool} {d : Obj I → ℕ}
  (f : Valid (wrap s L) p d C)

include f
theorem few : yieldOf (outside p) ≤ C := by
  let U := univ.filter fun j => outside p j=true
  have c (j : Big I) : d (.inr j)+s.b≤C := (f.1 (.inr j)).2
  let y := fun j : Big I => d (.inr j)
  have q {i j : Big I} (a : i∈U) (b : i<j) : y i≠y j := by
    have g := f.2 (.inr i) (mem_filter.mp a).2 (.inr j) false
      (Nat.add_lt_add_left (show i.val<j.val from b) 0)
      (show 0+j.val < 3*Fintype.card I+i.val by omega)
    change Apart (y i) s.b (y j) s.b at g
    have := s.hb
    unfold Apart at g
    omega
  have h : Set.InjOn y (U : Set (Big I)) := by
    intro i t j u e
    rcases lt_trichotomy i j with l|l|l
    · exact (q t l e).elim
    · exact l
    exact (q u l e.symm).elim
  have z : U.image y ⊆ range C := by
    intro x e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (lt_of_lt_of_le (Nat.lt_add_of_pos_right s.hb) (c j))
  have w := card_le_card z
  rw [card_image_of_injOn h,card_range] at w
  exact w

theorem avoids (w : C/s.a=k+2) (a : Page L) {j : Big I} (h : outside p j=true) :
    ∃ r : Clock.Slot k, ∀ i,color w f i≠r := by
  have g : d (.inr j) + s.b ≤ C := (f.1 (.inr j)).2
  have b := s.hab
  refine ⟨⟨d (.inr j)/s.a,by rw [←w];exact index_valid (by omega) s.ha⟩,?_⟩
  intro i e
  obtain ⟨l,r⟩ := inner a i false
  have z := f.2 (.inr j) h (.inl i) false
    (show tick L (.inr j,false)<tick L (.inl i,false) by
      change 0+j.val < tick L (.inl i,false)
      rw [zero_add]
      exact j.isLt.trans_le l)
    (r.trans_le (Nat.le_add_right _ _))
  exact touch s (u:=s.a) (f.1 (.inl i)).1 rfl _ (congrArg Fin.val e) z.symm

end Twin.Collar
