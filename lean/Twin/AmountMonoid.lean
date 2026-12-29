import Twin.Smallest
import Twin.SeamComplete

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}

def sumFee (s : Spec) (t : ℕ) := ∃ u v : ℕ,t=s.ca*u+s.cb*v

theorem addition {A B : ℕ} {x y : ℤ} (a : Gap.Coin A B x) (b : Gap.Coin A B y) :
    Gap.Coin A B (x+y) := by
  obtain ⟨r,t,h,j,e⟩ := a
  obtain ⟨u,v,g,f,q⟩ := b
  exact ⟨r+u,t+v,add_nonneg h g,add_nonneg j f,by rw [e,q];ring⟩

def allowed (s : Spec) (d : ℕ) := Gap.Spectrum s d

namespace allowed

theorem empty (s) : allowed s 0 :=
  ⟨0,0,by simp,by simp,by simp⟩

theorem first (s) : allowed s s.ca := Gap.unitSmall s
theorem second (s) : allowed s s.cb := Gap.unitLarge s

theorem add (a : allowed s i) (b : allowed s j) : allowed s (i+j) := by
  unfold allowed at *
  rw [Gap.coin_iff] at a b
  rw [Gap.coin_iff,Nat.cast_add,mul_add,mul_add]
  exact ⟨addition a.1 b.1,addition a.2 b.2⟩

theorem times (a : allowed s i) (n) : allowed s (i*n) := by
  induction n with
  | zero => rw [mul_zero];exact empty s
  | succ n ih => rw [Nat.mul_succ];exact ih.add a

theorem of_fee (h : sumFee s i) : allowed s i := by
  obtain ⟨u,v,rfl⟩ := h
  exact ((first s).times _).add ((second s).times _)

theorem sub (h : Gap.Spectrum s ((i:ℤ)-j)) (g : j≤i) : allowed s (i-j) := by
  rw [allowed,Nat.cast_sub g]
  exact h

end allowed

theorem add_sum (a : sumFee s i) (b : sumFee s j) : sumFee s (i+j) := by
  obtain ⟨f,g,rfl⟩ := a
  obtain ⟨p,q,rfl⟩ := b
  exact ⟨f+p,g+q,by ring⟩

theorem value_sum {I : Type} [Fintype I] (L : Line I) (s : Spec) (p) :
    sumFee s (L.value s p) := by
  unfold Line.value
  generalize (univ : Finset I)=A
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert k A ne ih =>
    rw [sum_insert ne]
    apply add_sum _ ih
    unfold Spec.fee
    split_ifs
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
    exact ⟨0,0,by simp⟩

end
end Twin.Amount
