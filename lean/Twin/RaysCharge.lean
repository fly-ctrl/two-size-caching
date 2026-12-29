import Twin.RaysTriangle

namespace Twin.Rays
open Finset Capsule Row

def limit (s : Spec) :=
  let a := min (s.a*s.x) (s.b*s.y)
  if s.x=s.y then a else min a (s.L*(max s.x s.y-min s.x s.y))

theorem bound_small (s : Spec) : limit s ≤ s.a*s.x := by
  simp only [limit]
  split <;> omega

theorem bound_large (s : Spec) : limit s ≤ s.b*s.y := by
  simp only [limit]
  split <;> omega

def bottom (s : Spec) := max s.x s.y

theorem enough (s : Spec) : limit s≤s.a*bottom s :=
  (bound_small s).trans (Nat.mul_le_mul_left _ (le_max_left _ _))

variable {N A B : Net} {s : Spec} {w l u v C D : ℕ}

theorem total (h : N.Good s w l u) (p : N.Pick) :
    s.scale*N.gain s p=∑ t ∈ Ico l u, N.level p t := by
  unfold Net.gain Net.level Net.eval
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i = true
  · simp only [hi, if_true]
    have e : (Ico l u).filter (fun t => (N.job i).l ≤ t ∧ t < (N.job i).r) =
        Ico (N.job i).l (N.job i).r := by
      ext t
      have := h.bounds i
      simp only [mem_filter, mem_Ico]
      omega
    rw [← sum_filter,e,sum_const,Nat.card_Ico,h.span i,s.unit_price (h.sizes i),Nat.mul_comm]
    simp
  simp [hi]

structure Charge (s : Spec) (N : Net) (p : N.Pick) (C l u D : ℕ) : Prop where
  hold : ∀ t,l≤t → t<u → N.level p t ≤ C
  account : ∀ t,l<t → t<u → ∀ r,N.level p (t-1)+N.starts p t r≤C+N.stops p t r
  price : s.scale*N.gain s p+D=(u-l)*C

variable {p : N.Pick}

theorem bill (a : N.Good s w l u) (h : ∀ t,l≤t → t<u → N.level p t ≤ C) :
    ∃ d,s.scale*N.gain s p+d=(u-l)*C := by
  refine ⟨_ - s.scale*N.gain s p, Nat.add_sub_of_le ?_⟩
  rw [total a p]
  have k := Finset.sum_le_sum (s:=Ico l u) (f:=N.level p) (g:=fun _ => C)
    (fun t i => h t (mem_Ico.mp i).1 (mem_Ico.mp i).2)
  simpa using k

theorem Charge.tight (q : Charge s N p C l u 0) (a : N.Good s w l u) :
    N.Packed p C l u := by
  have f : ∀ t, l≤t → t<u → N.level p t=C := by
    have e : ∑ t∈Ico l u,N.level p t = ∑ _t∈Ico l u,C := by
      rw [← total a p]
      simpa using q.price
    have d : ∀ t ∈ Ico l u,N.level p t ≤ C :=
      fun t i => q.hold t (mem_Ico.mp i).1 (mem_Ico.mp i).2
    exact fun t i j => (Finset.sum_eq_sum_iff_of_le d).mp e t (mem_Ico.mpr ⟨i,j⟩)
  refine ⟨f,fun t i j r => ?_⟩
  have := q.account t i j r
  have := f (t-1) (by omega) (by omega)
  omega

end Twin.Rays
