import Twin.Markers

namespace Twin.Calendar
open Net

variable {s : Spec} {n T t c d : ℕ} {N : Net} {e f : Job}

theorem mobile (h : e.i=10*(c+1)+4) : shifts e := by unfold shifts;omega

theorem flat_move (x : on e t) (h : e.i=10*c+5) (g : e.j=10*c+1)
    (p : f.i=10*(d+1)+4) (q : f.j=10*d+3) (a : synced e f) :
    agree (atom N t e) (atom N t f) (atom N (t+1) e) (atom N (t+1) f) := by
  rw [atom_flat h g,atom_move p q,atom_flat h g,atom_move p q]
  unfold on at x;unfold synced at a;unfold agree
  split_ifs <;> omega

namespace Aligned
variable (a : Aligned s n T N)
include a

theorem both_real {i j : N.Id} (x : on (N.job i) t) (y : on (N.job j) t) :
    agree (atom N t (N.job i)) (atom N t (N.job j)) (atom N (t+1) (N.job i))
      (atom N (t+1) (N.job j)) := by
  have m := (a.synch i j).1 t x y
  rcases a.street i with ⟨c,_,_,h,g⟩|⟨c,_,_,h,g⟩ <;>
    rcases a.street j with ⟨d,_,_,p,q⟩|⟨d,_,_,p,q⟩
  · have e : c=d → (N.job i).r=(N.job j).r := fun _ => (m (Or.inl (by omega))).2
    rw [atom_flat h g,atom_flat p q,atom_flat h g,atom_flat p q]
    unfold agree
    split_ifs <;> grind
  · exact flat_move x h g p q (m (Or.inr (.inr (mobile p))))
  · exact swap_agree (flat_move y p q h g
      (by have := m (Or.inr (.inl (mobile h)));unfold synced at *;omega))
  · have z := m (Or.inr (.inl (mobile h)))
    rw [atom_move h g,atom_move p q,atom_move h g,atom_move p q]
    unfold synced at z; unfold agree
    split_ifs <;> omega

theorem with_pair {i : N.Id} (x : on (N.job i) t) (c l : ℕ) (p : l ≤ t) (q : t < l+s.y) :
    agree (atom N t (N.job i)) (10*c+group N c t l)
      (atom N (t+1) (N.job i)) (10*c+group N c (t+1) l) := by
  rcases a.street i with ⟨d,_,_,e,f⟩|⟨d,_,_,e,f⟩
  · rw [atom_flat e f,atom_flat e f,if_neg (ne_of_lt x.2)]
    unfold agree
    rcases Nat.eq_zero_or_pos (offer N c (t+1)) with h|h
    · have := clean_day h l
      split_ifs <;> omega
    have := a.exchange h p q
    have := a.ends h x
    split_ifs <;> omega
  have y := mobile e
  have old := active_shift a.street a.synch a.good x y q c
  rw [atom_move e f,atom_move e f]
  have m : t+1 ≠ (N.job i).l := by have := x.1; omega
  have g : t < (N.job i).r := x.2
  have z : group N c (t+1) l = 2 ∨ group N c (t+1) l = 6 := by
    rcases Nat.eq_zero_or_pos (offer N c (t+1)) with h|h
    · exact Or.inr (by have := clean_day h l;omega)
    exact Or.inl (a.exchange h p q).2
  have o : t+1=(N.job i).r → c=d → group N c (t+1) l = 2 := by
    rintro u rfl
    exact (a.exchange (offer_one a.good i u.symm f) p q).2
  unfold agree
  split_ifs <;> grind

theorem align {i j : (cover s n T (mode N s) N).Id}
    (x : on ((cover s n T (mode N s) N).job i) t)
    (y : on ((cover s n T (mode N s) N).job j) t) :
    let e := (cover s n T (mode N s) N).job i
    let f := (cover s n T (mode N s) N).job j
    agree (atom N t e) (atom N t f) (atom N (t+1) e) (atom N (t+1) f) := by
  rcases i with i|⟨⟨c,l⟩,z⟩ <;> rcases j with j|⟨⟨d,u⟩,w⟩
  · exact a.both_real x y
  · dsimp only [cover,plus,tags,Sum.elim_inl,Sum.elim_inr]
    rw [atom_tag,atom_tag]
    exact a.with_pair x _ _ y.1 y.2
  · dsimp only [cover,plus,tags,Sum.elim_inl,Sum.elim_inr]
    rw [atom_tag,atom_tag]
    exact swap_agree (a.with_pair y _ _ x.1 x.2)
  dsimp only [cover,plus,tags,Sum.elim_inl,Sum.elim_inr]
  rw [atom_tag,atom_tag,atom_tag,atom_tag]
  exact a.groups x.1 x.2 y.1 y.2

end Aligned
end Twin.Calendar
