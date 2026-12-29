import Twin.SeamClear

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

def assigned (N : Net) (s : Spec) (T C : ℕ) (p : N.Pick) (f : N.Id → ℕ) :
    (deck N s T).Id → ℕ :=
  Sum.elim (fun i => if p i then f i else C) (fun j => C+s.b*j.2.val)

variable {d : ℕ} {f : N.Id → ℕ}

theorem Layout.fromLeft (a : Regular s N T p) (h : Layout N p T C d f)
    {e} {i : N.Id} {j : (rail s T).net.Id}
    (x : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inl i))
    (y : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inr j)) :
    (assigned N s T C p f (.inl i))+(N.job i).d≤assigned N s T C p f (.inr j) := by
  have g := clear a i j e x y
  change (if p i then f i else C)+(N.job i).d≤C+s.b*j.2.val
  rw [if_pos g]
  exact (h.cell i g).2.trans (Nat.le_add_right _ _)

theorem Layout.physical (a : Regular s N T p) (h : Layout N p T C d f) (b : s.L ∣ C) :
    Physical ((deck N s T).splitLine 3) (keep s T p) (C+s.L)
      (assigned N s T C p f) := by
  constructor
  · rintro (i|j)
    · change (N.job i).d∣(if p i then f i else C) ∧
        (if p i then f i else C)+(N.job i).d≤C+s.L
      split
      · rename_i hp
        exact ⟨(h.cell i hp).1,(h.cell i hp).2.trans (Nat.le_add_right ..)⟩
      exact ⟨aligned (a.order.sizes i) b,
        Nat.add_le_add_left ((s.small (a.order.sizes i)).trans s.b_le) C⟩
    change s.b∣C+s.b*j.2.val ∧ C+s.b*j.2.val+s.b≤C+s.L
    rw [add_assoc,← Nat.mul_succ]
    exact ⟨dvd_add (aligned (.inr rfl) b) (dvd_mul_right ..),
      Nat.add_le_add_left ((Nat.mul_le_mul_left s.b j.2.isLt).trans s.b_mul_h.le) C⟩
  rintro e (i|i) (j|j) ne x y
  · change Apart (if p i then f i else C) (N.job i).d (if p j then f j else C) (N.job j).d
    split_ifs with u v v
    · obtain ⟨t,l,r⟩ := clash a x y
      exact h.free t i j (fun z => ne (congrArg Sum.inl z)) u v l r
    · exact .inl (h.cell i u).2
    · exact .inr (h.cell j v).2
    exact (ne ((x.resolve_right fun m => u m.2).trans
      (y.resolve_right fun m => v m.2).symm)).elim
  · exact .inl (h.fromLeft a x y)
  · exact .inr (h.fromLeft a y x)
  apply ordered_cells C s.b (i:=i.2.val) (j:=j.2.val)
  intro he
  have l := sameDay a x y
  rcases i with ⟨r,u⟩
  rcases j with ⟨v,w⟩
  change r=v at l
  subst v
  exact ne (congrArg Sum.inr (congrArg (Sigma.mk r) (Fin.ext he)))

theorem Layout.low (a : Regular s N T p) (h : Layout N p T C d f) (b : s.L ∣ C)
    (u : d≤C) : Low ((deck N s T).splitLine 3) (keep s T p)
      (C+s.L) (row (deck N s T) T) d := by
  refine ⟨_,h.physical a b,?_⟩
  rintro (i|j) e
  · have t := (afterward (deck_order a) _).mp e
    change d≤if p i then f i else C
    split
    · exact h.late i (by assumption) t.1 t.2
    exact u
  exact u.trans (Nat.le_add_right ..)

end
end Twin.Seam

