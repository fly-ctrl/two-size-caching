import Twin.EchoCuts

namespace Twin.Echo
open Line Classical
noncomputable section
variable {I : Type} [Fintype I] {d R C : ℕ} {L : Line I} {s : Spec}
variable (a : L.Word s) (x : Id I d R → ℝ)

def width (s : Spec) (d C : ℕ) := C+d*s.b

def amount (e : I × Bool) (j : Fin R) := ∑ i : Fin d, x (.inr (e,j,i))

def Rooms (L : Line I) (s : Spec) (C : ℕ) (x : Id I d R → ℝ) :=
  L.box (x ∘ Sum.inl) ∧
  (∀ y, 0 ≤ x (.inr y) ∧ x (.inr y) ≤ (s.b:ℝ)) ∧
  ∀ e j, L.cut (x ∘ Sum.inl) (L.atTime e) + amount x e j ≤ (width s d C:ℝ)

theorem group_sum {M : Type} [AddCommMonoid M] (e : I × Bool) (j : Fin R)
    (g : (I × Bool) × Fin R × Fin d → M) :
    ∑ t : (I × Bool) × Fin R × Fin d, (if t.1=e ∧ t.2.1=j then g t else 0) = ∑ i, g (e,j,i) := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
    · simp
    · intro k _ n
      simp [n]
    · simp
  · intro f _ n
    simp [n]
  · simp

include a in
theorem rooms {f : Bool} (hd : 0 < d)
    (p : (line d R L s).relax f (width s d C) x) : Rooms L s C x := by
  obtain ⟨b,c⟩ := (word d R a).weak p
  refine ⟨fun i => b (.inl i),fun y => b (.inr y),?_⟩
  intro e j
  have u : j.val*(d+d)+d < step d R := by
    have g := Nat.mul_le_mul_right (d+d) j.isLt
    rw [Nat.succ_mul] at g
    unfold step
    omega
  specialize c (start d R (L.atTime e)+(j.val*(d+d)+d))
  rw [cut,Fintype.sum_sum_type] at c
  simp only [original s L _ u,middle a d R e j hd] at c
  classical
  rw [group_sum e j (fun t => x (.inr t))] at c
  exact c

def together (s : Spec) (d R : ℕ) (z : I → ℝ) : Id I d R → ℝ :=
  Sum.elim z (fun _ => (s.b:ℝ))

def totalFee (s : Spec) (I : Type) [Fintype I] (d R : ℕ) :=
  Line.length I * (R*(d*s.cb))

theorem projection {z : I → ℝ} (hr : 0 < R)
    (h : Rooms L s C (together s d R z)) (a : L.Word s) :
    L.LP C z := by
  refine ⟨h.1,?_⟩
  intro t
  by_cases ht : t < length I
  · obtain ⟨e,rfl,_⟩ := a.covers t ht
    have q := h.2.2 e ⟨0,hr⟩
    simp only [amount,together,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,width,Nat.cast_add,Nat.cast_mul,add_le_add_iff_right] at q
    exact q
  have off (i : I) : ¬L.active t i := fun x => ht (x.2.trans (a.bound (i,true)))
  simp [cut,off]

end
end Twin.Echo
