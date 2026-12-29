import Twin.BinaryBound

namespace Twin.Binary
open Finset Poly
section

variable {s : Spec} {n t C Z : ℕ} {L : Line (Fin n)}
  {p : Fin n → Bool} {d : Fin n → ℕ}

theorem short_value (e : Enough s n t) (p : Fin n → Bool) :
    L.value s p<t := by
  apply bill e
  intro i
  split
  · exact feeBound _ _
  exact Nat.zero_le _

theorem enough_profit (e : Enough s n t) :
    min t Z≤L.value s p ↔ Z≤L.value s p := by
  have := short_value (L:=L) e p
  omega

theorem fits (e : Enough s n t) (g : L.Word s) :
    L.Fits p (min t C) ↔ L.Fits p C := by
  constructor
  · exact fun h u => (h u).trans (min_le_right _ _)
  intro h u
  refine le_min (occupy e ?_) (h u)
  intro i
  split_ifs <;> first | exact small_size (g.sizes i) | exact Nat.zero_le _

theorem allot (e : Enough s n t) (g : L.Word s) : L.Fixed p t (slot s) :=
  ⟨fun i _ => slot_fit e i (g.sizes i),
   fun i j b _ _ _ _ => slot_apart b (g.sizes i) (g.sizes j)⟩

theorem allot_mono (h : L.Fixed p t d) (e : t≤C) : L.Fixed p C d :=
  ⟨fun i u => ⟨(h.1 i u).1,(h.1 i u).2.trans e⟩,h.2⟩

theorem fixed (e : Enough s n t) (g : L.Word s) :
    (∃ d,L.Fixed p (min t C) d) ↔ ∃ d,L.Fixed p C d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,allot_mono h (min_le_right _ _)⟩
  intro h
  rcases le_total t C with l|l
  · rw [min_eq_left l]
    exact ⟨_,allot e g⟩
  rwa [min_eq_right l]

end
end Twin.Binary
