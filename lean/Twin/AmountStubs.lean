import Twin.AmountSerial

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

def stubs (d n : ℕ) : Line (Fin n) where
  atTime e := 2*e.1.val+(if e.2 then 1 else 0)
  size _ := d

theorem consecutive (h : s.size d) (n) : (stubs d n).Word s := by
  refine ⟨fun _ => Nat.lt_succ_self _,?_,?_,fun _ => h⟩
  · rintro ⟨i,b⟩
    simp only [stubs,Line.length,Fintype.card_fin]
    split <;> omega
  rintro ⟨i,b⟩ ⟨j,c⟩ t
  cases b <;> cases c <;>
    simp only [stubs,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,Fin.ext_iff] at t ⊢ <;>
    first |omega | simp;omega

def take (n i : ℕ) := fun k : Fin n => decide (k.val<i)

theorem take_cost (s : Spec) (d) (g : i≤n) : (stubs d n).value s (take n i)=s.fee d*i := by
  simp only [Line.value,stubs,take,decide_eq_true_eq]
  rw [← sum_filter,sum_const,Fin.card_filter_val_lt,min_eq_right g,smul_eq_mul,mul_comm]

theorem take_free (h : s.size d) (b : s.b≤C) (p : Fin n → Bool) :
    Physical (stubs d n) p C (fun _ => 0) := by
  refine ⟨fun _ => ⟨dvd_zero _,(zero_add d).trans_le ((s.small h).trans b)⟩,?_⟩
  intro e i j ne x y
  have w := consecutive h n
  have u : 2*i.val + 0 < 2*j.val + 1 := Line.shared w (between w x) (between w y)
  have v : 2*j.val + 0 < 2*i.val + 1 := Line.shared w (between w y) (between w x)
  exact (ne (Fin.ext (by omega))).elim

theorem release (h : s.size d) (b : s.b≤C) (g : i≤n) :
    holds (stubs d n) s C (s.fee d*i) :=
  ⟨_,_,take_free h b _,take_cost s d g⟩

theorem take_le (s : Spec) (d) (p : Fin n → Bool) : (stubs d n).value s p≤s.fee d*n := by
  rw [← take_cost s d (le_refl n)]
  apply sum_le_sum
  intro i _
  have : take n n i=true := decide_eq_true i.isLt
  rw [if_pos this]
  split <;> omega

def fullAmounts (d n : ℕ) := (stubs d n).units (take n n)

theorem stub_cert (a : s.size d) (b : s.b≤C) (n) :
    Cert (stubs d n) s C (s.fee d*n) (fullAmounts d n) := by
  let L := stubs d n
  have w := consecutive a n
  have f := take_free a b (take n n)
  have e := take_cost s d (le_refl n)
  refine ⟨w,?_,(L.forced_binary ..).mpr f.valid⟩
  rw [← e]
  apply whole w (fit w f)
  intro x g
  rw [← w.binary_profit]
  unfold profit
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [units,if_pos (show take n n i=true from decide_eq_true i.isLt)]
  exact (g.1 i).2

end
end Twin.Amount

