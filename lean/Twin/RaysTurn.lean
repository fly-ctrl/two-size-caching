import Twin.RaysPure

namespace Twin.Rays
open Finset Capsule Row

namespace Turn
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)
open Capsule.Mix

theorem rim (i : (net s M t).Id) :
    ((net s M t).job i).l=t ∨ ((net s M t).job i).r=finish s t := by
  rcases i with (i|j)|b
  · exact Or.inl rfl
  · exact Or.inr rfl
  exact Or.inl rfl

variable (p : (net s M t).Pick)

def count (r : ℕ) := (net s M t).eval p fun j => if j.d=r then r else 0

theorem aligned (r : ℕ) : r ∣ count s M t p r := by
  apply Finset.dvd_sum
  intro i _
  split
  · dsimp only
    split
    · exact dvd_refl _
    exact dvd_zero _
  exact dvd_zero _

def head := (net s M t).level p t
def tail := (net s M t).level p (finish s t - 1)
def center := (net s M t).level p (t+min s.x s.y)

theorem balance : head s M t p+tail s M t p =
    count s M t p s.a+count s M t p s.b := by
  unfold head tail count Net.level Net.eval
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := good s M t
  have r := rim s M t i
  have l := h.bounds i
  have w := h.span i
  have := s.hx
  have := s.hy
  have := s.hab
  dsimp only
  unfold Mix.finish at *
  rcases h.sizes i with e|e <;> rw [e] at w ⊢
  · rw [s.time_a] at w
    by_cases a : p i=true <;> simp only [a,↓reduceIte] <;> grind
  rw [s.time_b] at w
  by_cases a : p i=true <;> simp only [a,↓reduceIte] <;> grind

theorem fee : s.scale*(net s M t).gain s p =
    s.x*count s M t p s.a+s.y*count s M t p s.b := by
  unfold count Net.gain Net.eval
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have d := (good s M t).sizes i
  have k := s.unit_price d
  by_cases z : p i=true
  · simp only [z,if_true,k]
    rcases d with a|a <;> simp [a,s.hab.ne,s.hab.ne',mul_comm]
  simp [z]

theorem core (g : s.x ≠ s.y) :
    center s M t p=count s M t p (if s.x<s.y then s.b else s.a) := by
  unfold center count Net.level Net.eval
  apply sum_congr rfl
  intro i _
  have h := good s M t
  have r := rim s M t i
  have l := h.bounds i
  have w := h.span i
  have := s.hx
  have := s.hy
  have := s.hab
  dsimp only
  unfold Mix.finish at *
  rcases h.sizes i with e|e <;> rw [e] at w ⊢
  · rw [s.time_a] at w
    grind
  rw [s.time_b] at w
  grind

theorem gaps (u : ℕ) (h : t<u) (k : u<finish s t) (l : u=t+s.x ∨ u=t+s.y) :
    (net s M t).level p (u-1)=
      if u=t+min s.x s.y then head s M t p else center s M t p := by
  unfold head center
  have := s.hx
  have := s.hy
  split
  · rw [level_in,level]
    have left : ∀ i : Fin n,t≤u-1 ∧ u-1<mid s M t i := by
      intro i
      unfold mid
      split <;> omega
    have right : ∀ i : Fin n,¬mid s M t i ≤ u-1 := fun i => not_le.mpr (left i).2
    simp [left,right,show t≤u-1 by omega,show u-1<t+s.x by omega]
  rw [level,level]
  unfold mid Mix.finish at *
  congr 2
  · apply sum_congr rfl
    intro i _
    split_ifs <;> first | rfl | omega
  · apply sum_congr rfl
    intro i _
    split_ifs <;> first | rfl | omega
  apply propext
  omega

end Turn

end Twin.Rays
