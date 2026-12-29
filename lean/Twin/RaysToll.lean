import Twin.RaysWord

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

theorem amount {N i : ℕ} (d : ℕ) :
    (∑ k : Fin N, if i≤k.val then (d:ℝ) else 0) = ((d*(N-i):ℕ):ℝ) := by
  have f : (univ.filter (fun k : Fin N => i≤k.val)).card = N-i := by
    rw [← Finset.card_image_of_injective _ (Fin.val_injective (n:=N))]
    have l : (univ.filter (fun k : Fin N => i≤k.val)).image Fin.val=Ico i N := by
      ext t
      rw [mem_image,mem_Ico]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact ⟨(mem_filter.mp h).2,x.isLt⟩
      rintro ⟨a,b⟩
      exact ⟨⟨t,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
    rw [l,Nat.card_Ico]
  rw [← sum_filter,sum_const,f,nsmul_eq_mul,mul_comm,Nat.cast_mul]

theorem crowded :
    (capacity s v:ℝ)<back G.path G.cut (G.path.units (fun _ => true)) + ((2*s.L:ℕ):ℝ) := by
  rw [back,Fintype.sum_sum_type]
  simp only [leave_small,leave_large,Line.units,↓reduceIte]
  change _ < ((∑ k : Fin (2*s.m),if G.i≤k.val then (s.a:ℝ) else 0)+
      (∑ k : Fin (big s v),if G.j≤k.val then (s.b:ℝ) else 0))+_
  rw [amount,amount,← Nat.cast_add,← Nat.cast_add,Nat.cast_lt]
  have x := G.tier.cost
  have l := sizeB (s:=s) (v:=v)
  have m := sizeA (s:=s)
  have p := Nat.mul_le_mul_left s.a G.ib.le
  have q := Nat.mul_le_mul_left s.b G.last.le
  rw [mul_tsub,mul_tsub]
  omega

theorem lose (p : Ix s v → Bool) {i} (h : p i=false) :
    G.path.value s p+s.fee (G.path.size i)≤G.path.value s (fun _ => true) := by
  rw [Line.value,Line.value]
  let g : Ix s v → ℕ := fun k => if i=k then s.fee (G.path.size i) else 0
  have e : ∑ k,g k=s.fee (G.path.size i) := by simp [g]
  rw [← e,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases k : i=j
  · subst j; simp [g,h]
  cases p j <;> simp [g,k]

theorem positivity (i : Ix s v) : gap s≤s.fee (G.path.size i) := by
  cases i
  · change _≤s.fee s.a
    rw [s.fee_a]
    unfold gap
    split <;> omega
  change _≤s.fee s.b
  rw [s.fee_b]
  unfold gap
  split
  next k =>
    have := Nat.mul_lt_mul_of_pos_right s.hab s.hca
    unfold Spec.x Spec.y at k
    exact (Nat.lt_of_mul_lt_mul_left (show s.a*s.ca<s.a*s.cb by omega)).le
  omega

end Start.Setup

end

end Twin.Rays
