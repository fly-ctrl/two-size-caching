import Twin.CapsuleBlock

namespace Twin.Capsule
open Finset Row

variable {n : ℕ}

theorem increasing (V : Row n) {i j : ℕ} (a : i≤j) : pre V i ≤ pre V j := by
  unfold pre
  apply sum_le_sum
  intro k _
  split_ifs <;> omega

def loose (i j : Job) (x y : ℕ) :=
  Apart x i.d y j.d ∨ i.before j ∨ j.before i

theorem loose.swap {i j : Job} {x y : ℕ} (g : loose i j x y) : loose j i y x := by
  rcases g with a|a
  · exact .inl a.symm
  exact .inr a.symm

structure Stored (G : Board) (C : ℕ) (p : G.N.Pick) (d : G.N.Id → ℕ) : Prop where
  cell : ∀ i, (G.N.job i).d ∣ d i ∧ d i+(G.N.job i).d ≤ C
  free : ∀ i j, i≠j → p i=true → p j=true →
    loose (G.N.job i) (G.N.job j) (d i) (d j)
  use : ∀ i, p i=false → G.lead i=false ∧
    ∃ j, G.lead j=true ∧ p j=true ∧ G.N.job j=G.N.job i ∧ d j=d i

def entry (e : Job) (x t : ℕ) (V : Row n) := e.l=t → x+e.d≤pre V e.i
def exit (e : Job) (x t : ℕ) (V : Row n) := e.r=t → pre V (e.j-1)≤x

structure Housed (G : Board) (C t u : ℕ) (V W : Row n)
    (p : G.N.Pick) (d : G.N.Id → ℕ) : Prop extends Stored G C p d where
  first : ∀ i, p i=true → entry (G.N.job i) (d i) t V
  last : ∀ i, p i=true → exit (G.N.job i) (d i) u W

variable {s : Spec} {C t u w : ℕ} {V W U : Row n} {A B : Board}
    {p : A.N.Pick} {q : B.N.Pick} {d : A.N.Id → ℕ} {e : B.N.Id → ℕ}

theorem junction {i j : Job} {x y : ℕ} (l : i.r≤u) (r : u≤j.l)
    (a : exit i x u V) (b : entry j y u V) : loose i j x y := by
  by_cases h : i.before j
  · exact .inr (.inl h)
  unfold Job.before at h
  exact .inl (.inr (((b (by omega)).trans (increasing V (by omega : j.i≤i.j-1))).trans
    (a (by omega))))

theorem Housed.sum (a : Housed A C t u V W p d) (b : Housed B C u w W U q e)
    (g : A.N.Good s (n+3) t u) (h : B.N.Good s (n+3) u w) (tu : t<u) (uw : u<w) :
    Housed (A.plus B) C t w V U (Sum.elim p q) (Sum.elim d e) := by
  have c (i j) (x : p i=true) (y : q j=true) :=
    junction (g.bounds i).2.2 (h.bounds j).1 (a.last i x) (b.first j y)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rintro (i|j)
    · exact a.cell i
    exact b.cell j
  · rintro (i|i) (j|j) ne x y
    · exact a.free i j (fun eq => ne (congrArg Sum.inl eq)) x y
    · exact c i j x y
    · exact (c j i y x).swap
    exact b.free i j (fun eq => ne (congrArg Sum.inr eq)) x y
  · rintro (i|i) x
    · obtain ⟨m,j,l,r,f,k⟩ := a.use i x
      exact ⟨m,.inl j,l,r,f,k⟩
    obtain ⟨m,j,l,r,f,k⟩ := b.use i x
    exact ⟨m,.inr j,l,r,f,k⟩
  · rintro (i|j) x
    · exact a.first i x
    exact fun y => ((tu.trans_le (h.bounds j).1).ne y.symm).elim
  rintro (i|j) x
  · exact fun y => (((g.bounds i).2.2.trans_lt uw).ne y).elim
  exact b.last j x

end Twin.Capsule

