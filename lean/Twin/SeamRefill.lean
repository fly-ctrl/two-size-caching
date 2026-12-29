import Twin.SeamReserve

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}
variable {M r : ℕ} {v : Fin U → ℕ} {w : Fin M → ℕ}

namespace Extended
variable (a : Extended N p s t W d r M U v w)
include a
theorem cell (b : s.L ∣ W) (z : s.size d) (h : d*r=s.L)
    (g : ∀ k,InCell W d (v k)) (k) : InCell (volume s W N.count) d (w k) := by
  rcases a.view k with ⟨l,_,o⟩|c
  · rw [o]
    exact ⟨(g l).1,(g l).2.trans (by unfold volume;omega)⟩
  have u := roomHigh (c.range h)
  obtain ⟨y,_,eq⟩ := c
  exact ⟨eq.symm ▸ dvd_add (start_multiple z b) (dvd_mul_right ..),u⟩

theorem late (g : l≤W) (h : d*r=s.L) (z : ∀ k : Fin U,i≤k.val → l≤v k)
    (k : Fin M) (u : i≤k.val) : l≤w k := by
  rcases a.view k with ⟨j,r,o⟩|c
  · rw [o]
    exact z _ (r ▸ u)
  exact g.trans (roomLow (c.range h))

theorem separate (u : Gap.Pair.Straight N s T) (z : s.size d) (h : d*r=s.L)
    (g : ∀ k,InCell W d (v k)) (b k) (hp : p b=true) (x : overlap N t b) :
    Apart (home N s W b) (N.job b).d (w k) d := by
  rcases a.view k with ⟨j,_,o⟩|c
  · rw [o]
    exact Or.inr ((g j).2.trans (roomLow (at_home u W b)))
  exact c.home u z h _ hp x

end Extended

structure Pool (s : Spec) (W l i j U V : ℕ) (a : Fin U → ℕ) (b : Fin V → ℕ) : Prop where
  lr : ∀ k r,Apart (a k) s.a (b r) s.b
  ll : ∀ k r,k≠r → Apart (a k) s.a (a r) s.a
  rr : ∀ k r,k≠r → Apart (b k) s.b (b r) s.b
  acell : ∀ k,InCell W s.a (a k)
  bcell : ∀ k,InCell W s.b (b k)
  alate : ∀ k : Fin U,i≤k.val → l≤a k
  blate : ∀ k : Fin V,j≤k.val → l≤b k

variable {a : Fin U → ℕ} {b : Fin V → ℕ}

theorem Pool.extend (h : Pool s W l i j U V a b) (f : Gap.Pair.Straight N s T)
    (g : s.L∣W) (e : l≤W)
    (x : m=U+(gaps N p t s.a s.m).card) (y : n=V+(gaps N p t s.b s.h).card) :
    ∃ u v,Fitted N s p t (volume s W N.count) l i j m n (home N s W) u v := by
  obtain ⟨u,c⟩ := seat s x s.a_mul_m h.acell h.ll
  obtain ⟨v,d⟩ := seat s y s.b_mul_h h.bcell h.rr
  refine ⟨u,v,c.cell g (.inl rfl) s.a_mul_m h.acell,d.cell g (.inr rfl) s.b_mul_h h.bcell,
    c.late e s.a_mul_m h.alate,d.late e s.b_mul_h h.blate,c.own,d.own,?_,
    c.separate f (.inl rfl) s.a_mul_m h.acell,d.separate f (.inr rfl) s.b_mul_h h.bcell⟩
  intro k r
  rcases c.view k with ⟨q,_,g⟩|q <;> rcases d.view r with ⟨o,_,z⟩|o
  · rw [g,z]
    exact h.lr q o
  · rw [g]
    exact Or.inl ((h.acell q).2.trans (roomLow (o.range s.b_mul_h)))
  · rw [z]
    exact Or.inr ((h.bcell o).2.trans (roomLow (q.range s.a_mul_m)))
  exact roomBoth (q.range s.a_mul_m) (o.range s.b_mul_h)

end
end Twin.Seam

