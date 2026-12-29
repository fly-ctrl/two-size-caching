import Twin.BinaryPaths

namespace Twin.Binary
open Finset Poly
section

variable {s : Spec} {n t C Z : ℕ} {W : Input (Fin n)}
    {b : Bool} {x : Inventory (Fin n)} {d : Fin n → ℕ}

theorem short_cost (e : Enough s W.len t) : W.cost s x≤t := by
  apply le_of_lt
  apply bill e
  intro i
  split
  · exact Nat.zero_le _
  exact feeBound _ _

theorem paid (e : Enough s W.len t) : W.cost s x ≤ min t Z ↔ W.cost s x ≤ Z :=
  ⟨fun h => h.trans (min_le_right _ _),fun h => le_min (short_cost e) h⟩

theorem stay (e : Enough s n t) (g : W.Twice s) :
    W.Run b (min t C) x ↔ W.Run b C x := by
  constructor
  · exact fun h => ⟨h.empty,h.grow,fun u => (h.space u).trans (min_le_right _ _)⟩
  intro h
  refine ⟨h.empty,h.grow,fun u => le_min (occupy e ?_) (h.space u)⟩
  intro i
  split
  · exact small_size (g.1 i)
  exact Nat.zero_le _

theorem sites (e : Enough s n t) (g : W.Twice s) : W.Places b x t (slot s) :=
  ⟨fun _ i _ => slot_fit e i (g.1 i),
   fun _ i j u _ _ => slot_apart u (g.1 i) (g.1 j)⟩

theorem sites_mono (h : W.Places b x t d) (e : t≤C) : W.Places b x C d :=
  ⟨fun k i u => ⟨(h.1 k i u).1,(h.1 k i u).2.trans e⟩,h.2⟩

theorem locate_all (e : Enough s n t) (g : W.Twice s) :
    (∃ d,W.Places b x (min t C) d) ↔ ∃ d,W.Places b x C d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,sites_mono h (min_le_right _ _)⟩
  intro h
  rcases le_total t C with l|l
  · rw [min_eq_left l]
    exact ⟨_,sites e g⟩
  rwa [min_eq_right l]

end
end Twin.Binary
