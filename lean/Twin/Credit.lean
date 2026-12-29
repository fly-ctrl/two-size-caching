import Twin.Shuttle

/-! A moving credit carries the one missing copy, if any. The same formula
covers a vertex that was tested but not selected. -/
namespace Twin.Calendar
open Row Finset
variable {n : ℕ} (s : Spec) (M S : Finset (Fin n)) (r : ℕ)

def discount : Row n := fun i => if i ∈ S ∩ M ∧ i.val < r then s.a else 0
def balance : Row n := fun i => Row.mark s S i - discount s M S r i
def credit := ∑ i, discount s M S r i
def bill : Port := pre (balance s M S r) + single (r+1) (credit s M S r)

theorem balanced (i : Fin n) :
    balance s M S r i + discount s M S r i = Row.mark s S i := by
  apply Nat.sub_add_cancel
  unfold discount
  split
  · next h => simpa [Row.mark,(mem_inter.mp h.1).1] using s.a_le
  exact Nat.zero_le _

theorem total : (∑ i, balance s M S r i) + credit s M S r = S.card*s.L := by
  unfold credit
  rw [← sum_add_distrib,← mark_sum]
  exact sum_congr rfl fun i _ => balanced s M S r i

theorem small_balance (i : Fin n) :
    balance s M S r i ≤ s.a*s.m ∧ s.a ∣ balance s M S r i := by
  rw [s.a_mul_m]
  apply And.intro
  · have := balanced s M S r i
    unfold Row.mark at this
    split at this <;> omega
  unfold balance Row.mark discount
  apply Nat.dvd_sub
  · split
    · exact Nat.dvd_lcm_left _ _
    exact dvd_zero _
  split
  · exact dvd_refl _
  exact dvd_zero _

theorem small_credit (ok : (S ∩ M).card ≤ 1) :
    credit s M S r = 0 ∨ credit s M S r = s.a := by
  let P := univ.filter fun i : Fin n => i ∈ S ∩ M ∧ i.val < r
  have z : P.card ≤ 1 := (card_le_card (show P ⊆ S ∩ M from
    fun _ a => (mem_filter.mp a).2.1)).trans ok
  have e : credit s M S r = P.card * s.a := by
    unfold credit discount
    rw [← sum_filter,sum_const,smul_eq_mul]
  rcases (show P.card = 0 ∨ P.card = 1 by omega) with h|h <;> simp [e,h]

theorem after_move :
    pre (balance s M S (r+1)) + single (r+1) (credit s M S (r+1)) =
      bill s M S r := by
  funext q
  simp only [bill,Pi.add_apply,pre,single,credit]
  by_cases b : r+1 ≤ q
  · simp only [b,↓reduceIte,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases g : i.val < q
    · rw [if_pos g,if_pos g,balanced,balanced]
    have na : ¬ i.val < r+1 := by omega
    have nb : ¬ i.val < r := by omega
    simp [g,discount,na,nb]
  simp only [if_neg b,add_zero]
  apply sum_congr rfl
  intro i _
  by_cases g : i.val < q
  · have a : i.val < r := by omega
    simp [g,balance,discount,a,show i.val < r+1 by omega]
  simp [g]

theorem bill_le : bill s M S n ≤ pre (Row.mark s S) := by
  intro q
  simp only [bill,Pi.add_apply,single]
  split
  · next h =>
    rw [pre_end _ (show n ≤ q by omega),pre_end _ (show n ≤ q by omega),pre_all,pre_all,
      total,mark_sum]
  simp only [add_zero,pre]
  apply sum_le_sum
  intro i _
  have := balanced s M S n i
  split <;> omega

@[simp] theorem start_bill : bill s M S 0 = pre (Row.mark s S) := by
  funext q
  simp [bill,single,credit,pre,balance,discount]

end Twin.Calendar
