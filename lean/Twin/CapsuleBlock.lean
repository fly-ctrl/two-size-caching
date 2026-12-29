import Twin.Time
import Twin.CellHistory
import Twin.Rows

namespace Twin.Capsule
open Finset Row

structure Board where
  N : Net
  lead : N.Pick

def Board.plus (A B : Board) : Board :=
  ⟨A.N.plus B.N,Sum.elim A.lead B.lead⟩

structure Block (s : Spec) (n : ℕ) where
  duration : ℕ
  positive : 0<duration
  out : ℕ → Board
  good : ∀ t, (out t).N.Good s (n+3) t (t+duration)
  close : ∀ t p, ∃ V : Row n, ∀ r, (out t).N.stops p (t+duration) r = pre V r

namespace Block
variable {s : Spec} {n C : ℕ} (A B : Block s n)

theorem moves (t : ℕ) : t < t+A.duration := Nat.lt_add_of_pos_right A.positive

def seq : Block s n where
  duration := A.duration+B.duration
  positive := add_pos A.positive B.positive
  out t := (A.out t).plus (B.out (t+A.duration))
  good := by
    intro t
    rw [← Nat.add_assoc]
    exact (A.good t).join (B.good _) (A.moves t).le (B.moves _).le
  close := by
    intro t p
    simp only [Board.plus] at p ⊢
    let a : (A.out t).N.Pick := p ∘ Sum.inl
    let b : (B.out (t+A.duration)).N.Pick := p ∘ Sum.inr
    obtain ⟨V,h⟩ := B.close _ b
    refine ⟨V,fun r => ?_⟩
    rw [← Nat.add_assoc,Net.stops_plus,(A.good t).noStop a _ r (.inr (B.moves _)),zero_add]
    exact h r

def Run (C : ℕ) (V U : Row n) :=
  ∃ t p, (A.out t).N.Packed p C t (t+A.duration) ∧
    (∀ r, (A.out t).N.starts p t r ≤ pre V r) ∧
    (∀ r, (A.out t).N.stops p (t+A.duration) r = pre U r)

variable {A B} {V U : Row n}

theorem Run.split (q : (A.seq B).Run C V U) :
    ∃ W, A.Run C V W ∧ B.Run C W U := by
  obtain ⟨t,p,g,l,r⟩ := q
  simp only [seq, Board.plus,← Nat.add_assoc] at p g l r
  obtain ⟨m,a,b⟩ := (Net.packed_plus (A.good t) (B.good _) (A.moves t) (B.moves _) p).mp g
  obtain ⟨W,e⟩ := A.close t (p ∘ Sum.inl)
  refine ⟨W,⟨_,_,m,?_,e⟩,_,_,a,?_,?_⟩
  · intro i
    simpa only [Net.starts_plus,(B.good _).noStart _ _ i (.inl (A.moves t)),Nat.add_zero] using l i
  · intro i
    rw [← e]
    exact b i
  intro i
  simpa only [Net.stops_plus,(A.good t).noStop _ _ i (.inr (B.moves _)),Nat.zero_add] using r i
end Block

end Twin.Capsule
