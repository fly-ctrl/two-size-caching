import Twin.Lift

namespace Twin.Echo
open Line
noncomputable section
variable {I : Type} [Fintype I] {d R C : ℕ} {L : Line I} {s : Spec}
variable (x : Id I d R → ℝ) (z : I → ℝ)

def revenue (s : Spec) (e : I × Bool) (j : Fin R) :=
  amount x e j * (s.cb:ℝ) / s.b

def value (s : Spec) (e : I × Bool) :=
  ∑ j, revenue x s e j

theorem decompose (s : Spec) (L : Line I) :
    (line d R L s).profit s x = L.profit s (x ∘ Sum.inl) +
      ∑ i, (value x s (i,false) + value x s (i,true)) := by
  rw [profit,Fintype.sum_sum_type,Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,add_comm]
  simp only [line,Sum.elim_inr,s.fee_b,value,revenue,amount,
    Fintype.sum_prod_type,div_eq_mul_inv,Finset.sum_mul]

theorem face (s : Spec) (L : Line I) (d R : ℕ) :
    (line d R L s).profit s (together s d R z) = L.profit s z + totalFee s I d R := by
  have p := (Nat.cast_pos (α:=ℝ)).mpr s.hb
  rw [decompose]
  have q : together s d R z ∘ Sum.inl = z := rfl
  rw [q]
  simp only [value,revenue,amount,together,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,totalFee,Line.length]
  push_cast
  have e : (d:ℝ)*s.b*s.cb/s.b = (d:ℝ)*s.cb := by
    rw [mul_right_comm,mul_div_cancel_right₀ _ p.ne']
  rw [e]
  ring

def due (s : Spec) (L : Line I) (C : ℕ) (i : I) :=
  L.shave C z i * s.fee (L.size i) / L.size i

theorem payment (s : Spec) (L : Line I) (C : ℕ) :
    L.profit s z = L.profit s (L.clip C z) + ∑ i, due z s L C i := by
  simp only [profit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [clip,due,sub_mul,sub_div,sub_add_cancel]

variable {x z}

theorem group_le (h : Rooms L s C x) (e : I × Bool) (j : Fin R) {y : ℝ}
    (b : y ≤ L.excess C (x ∘ Sum.inl) (L.atTime e)) :
    revenue x s e j + y*s.cb/s.b ≤ ↑(d*s.cb:ℕ) := by
  have hb : 0 < (s.b:ℝ) := Nat.cast_pos.mpr s.hb
  have u : amount x e j ≤ (d:ℝ)*s.b := by
    calc
      _ ≤ ∑ _i : Fin d, (s.b:ℝ) := Finset.sum_le_sum fun _ _ => (h.2.1 _).2
      _ = _ := by simp
  have v : amount x e j + y ≤ (d:ℝ)*s.b := by
    have w := h.2.2 e j
    rw [width,Nat.cast_add,Nat.cast_mul] at w
    unfold excess at b
    rcases le_max_iff.mp b with t|t <;> linarith
  rw [revenue,← add_div,← add_mul,div_le_iff₀ hb,Nat.cast_mul,mul_right_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right v (by positivity)

theorem row_le (h : Rooms L s C x) (e : I × Bool) {y : ℝ}
    (b : y ≤ L.excess C (x ∘ Sum.inl) (L.atTime e)) :
    value x s e + R*(y*s.cb/s.b) ≤ (↑(R*(d*s.cb):ℕ):ℝ) := by
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => group_le h e j b)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at g
  rw [Nat.cast_mul]
  exact g

def Enough (s : Spec) (R : ℕ) :=
  ∀ u, s.size u → s.b * s.fee u ≤ R*s.cb*u

theorem enough_iff (s : Spec) (R : ℕ) :
    Enough s R ↔ s.b*s.ca ≤ R*s.cb*s.a := by
  constructor
  · intro h
    simpa using h s.a (Or.inl rfl)
  intro h u h'
  rcases h' with rfl|rfl
  · simpa using h
  have e : 0 < R := by
    by_contra! a
    rw [show R = 0 by omega,zero_mul,zero_mul] at h
    exact not_le.mpr (Nat.mul_pos s.hb s.hca) h
  rw [s.fee_b,mul_comm s.b]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left s.cb e)

theorem reimburse (q : Enough s R) (h : Rooms L s C x) (a : L.Word s) (i : I) :
    due (x ∘ Sum.inl) s L C i + (value x s (i,false) + value x s (i,true)) ≤
      2*↑(R*(d*s.cb):ℕ) := by
  let z := x ∘ Sum.inl
  let y := L.shave C z i
  have pos : 0 ≤ y := le_min (h.1 i).1 (le_max_left _ _)
  have u := row_le (y:=y) h (i,false) (min_le_right _ _)
  have v := row_le (y:=0) h (i,true) (le_max_left _ _)
  rw [zero_mul,zero_div,mul_zero,add_zero] at v
  have low : due z s L C i ≤ R*(y*s.cb/s.b) := by
    have b := (Nat.cast_pos (α:=ℝ)).mpr s.hb
    have e := (Nat.cast_pos (α:=ℝ)).mpr (s.pos (a.sizes i))
    change y*↑(s.fee (L.size i))/(L.size i:ℝ) ≤ _
    rw [← mul_div_assoc,div_le_div_iff₀ e b]
    have j : (s.b:ℝ)*s.fee (L.size i) ≤ (R:ℝ)*s.cb*(L.size i:ℝ) := by
      exact_mod_cast q _ (a.sizes i)
    linarith only [mul_le_mul_of_nonneg_left j pos]
  change due z _ _ _ _ + _ ≤ _
  linarith only [u,v,low]

end
end Twin.Echo
