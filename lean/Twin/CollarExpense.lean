import Twin.CollarOutside

namespace Twin.Collar
open Finset Direct

variable {I : Type} [Fintype I] (s : Spec) (L : Line I)

theorem weigh (c : ℕ) (p : I → Bool) :
    (∑ i,if p i then c else 0)=yieldOf p*c := by
  simp [yieldOf,←sum_filter]

theorem earned (p : Obj I → Bool) :
    (wrap s L).value s p=yieldOf (inside p)*s.ca + yieldOf (outside p)*s.cb := by
  rw [Line.value,Fintype.sum_sum_type,← weigh,← weigh]
  simp [inside,outside,wrap,Spec.fee,s.hab.ne']
  rfl

theorem all : (wrap s L).allFees s = Fintype.card I*s.ca + Fintype.card I*s.cb := by
  unfold Line.allFees
  rw [Fintype.sum_sum_type]
  simp [wrap,Spec.fee,s.hab.ne',Big]

variable {s L} {C : ℕ} {p : Obj I → Bool} {d : Obj I → ℕ}

theorem large_gain (f : Valid (wrap s L) p d C) (N t : ℕ)
    (g : C*s.cb < t) (h : (N+t)*s.ca ≤ (wrap s L).value s p) :
    N<yieldOf (inside p) := by
  rw [earned,add_mul] at h
  have r := Nat.mul_le_mul_right s.cb (few f)
  have m := Nat.le_mul_of_pos_right t s.hca
  by_contra! l
  have := Nat.mul_le_mul_right s.ca l
  omega

def choose (p : I → Bool) : Obj I → Bool := Sum.elim p (fun _ => false)

theorem income (p : I → Bool) : (wrap s L).value s (choose p)=yieldOf p*s.ca := by
  rw [earned]
  have z : yieldOf (outside (choose p))=0 := by simp [outside,choose,yieldOf]
  rw [z,zero_mul,add_zero]
  rfl

end Twin.Collar
