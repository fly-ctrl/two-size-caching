import Twin.Rigid

namespace Twin
namespace Line
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {p : I → Bool}
variable {f : Bool} {C : ℕ} {d : I → ℕ} (a : L.Word s)

theorem Fixed.optional (h : L.Fixed p C d) :
    a.input.Places false (L.retain p) C d := by
  constructor
  · intro t i b
    exact h.1 i ((a.served b).2.resolve_right fun x => Bool.false_ne_true x.1)
  · intro t i j u g w
    obtain ⟨li,a1⟩ := a.served g
    obtain ⟨lj,b1⟩ := a.served w
    exact h.2 i j u (a1.resolve_right fun x => Bool.false_ne_true x.1)
      (b1.resolve_right fun x => Bool.false_ne_true x.1) (shared a li lj) (shared a lj li)

def desk (p : I → Bool) (d : I → ℕ) (C : ℕ) : More I → ℕ :=
  Sum.elim (fun i => if p i then d i else C) (fun _ => C)

theorem Fixed.temporary (h : L.Fixed p C d) (i : I)
    (g : p i = false) (j : I) (q : p j = true) :
    Apart (desk p d C (.inl i)) (L.size i) (desk p d C (.inl j)) (L.size j) := by
  right
  simp only [desk,Sum.elim_inl,g,q,↓reduceIte,Bool.false_eq_true]
  exact (h.1 j q).2

theorem Fixed.guarded (h : L.Fixed p C d) (dvd : ∀ u, s.size u → u ∣ C) :
    a.expanded.input.Places true ((L.pad s).retain (Gap.put p)) (C+s.b) (desk p d C) := by
  constructor
  · rintro t (i|j) _
    · change L.size i ∣ (if p i then d i else C) ∧
        (if p i then d i else C) + L.size i ≤ C+s.b
      split
      · next hi => exact ⟨(h.1 i hi).1,(h.1 i hi).2.trans (Nat.le_add_right _ _)⟩
      exact ⟨dvd _ (a.sizes i),Nat.add_le_add_left (s.small (a.sizes i)) _⟩
    exact ⟨dvd _ (Or.inr rfl),le_rfl⟩
  · have guard (t : Fin a.expanded.input.len) (i : I) (j : Fin (length I))
        (q : a.expanded.input.needs true ((L.pad s).retain (Gap.put p)) t (.inl i))
        (z : a.expanded.input.needs true ((L.pad s).retain (Gap.put p)) t (.inr j)) :
        Apart (desk p d C (.inl i)) (L.size i) C s.b := by
      have c : 3*j.val+1 ≤ t.val ∧ t.val ≤ 3*j.val+2 := (a.expanded.served z).1
      have y : p i = true := (a.expanded.served q).2.resolve_right fun b => by
        have : t.val = 3*L.l i ∨ t.val = 3*L.r i := b.2
        omega
      left
      change (if p i then d i else C) + L.size i ≤ C
      rw [if_pos y]
      exact (h.1 _ y).2
    rintro t (i|i) (j|j) ne q z
    · have ij : i ≠ j := fun e => ne (congrArg Sum.inl e)
      obtain ⟨x,xb⟩ := a.expanded.served q
      obtain ⟨y,yb⟩ := a.expanded.served z
      cases f : p i <;> cases g : p j
      · have u := xb.resolve_left (show Gap.put p (.inl i) ≠ true from fun e => Bool.false_ne_true (f.symm.trans e))
        have v := yb.resolve_left (show Gap.put p (.inl j) ≠ true from fun e => Bool.false_ne_true (g.symm.trans e))
        have one : (.inl i : More I) = a.expanded.req t := ((a.expanded.twice _ _).mpr u.2).symm
        have two : (.inl j : More I) = a.expanded.req t := ((a.expanded.twice _ _).mpr v.2).symm
        exact (ne (one.trans two.symm)).elim
      · exact h.temporary i f j g
      · exact (h.temporary j g i f).symm
      have l : 3*L.l i < 3*L.r j := shared a.expanded x y
      have r : 3*L.l j < 3*L.r i := shared a.expanded y x
      change Apart (if p i then d i else C) (L.size i) (if p j then d j else C) (L.size j)
      rw [if_pos f,if_pos g]
      exact h.2 i j ij f g (by omega) (by omega)
    · exact guard t i j q z
    · exact (guard t j i z q).symm
    · have b : 3*i.val+1 ≤ t.val ∧ t.val ≤ 3*i.val+2 := (a.expanded.served q).1
      have c : 3*j.val+1 ≤ t.val ∧ t.val ≤ 3*j.val+2 := (a.expanded.served z).1
      exact (ne (congrArg Sum.inr (Fin.ext (by omega)))).elim

end Line
end Twin
