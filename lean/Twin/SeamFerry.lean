import Twin.SeamUnload

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

abbrev Tickets (x : Fin T → ℕ) := Σ t,Fin (x t)

abbrev daily (d e : ℕ) (x : Fin T → ℕ) : Net where
  Id := Tickets x
  num := (Gap.shortRow d 2 x).numbers
  job i := ⟨i.1.val,2,i.1.val+1,if i.2.val<e then 0 else 2,d⟩

theorem daily_valid {d : ℕ} (h : s.size d) (e : ℕ) (x : Fin T → ℕ) :
    Regular s (daily d e x) T (Gap.all _) := by
  have b (i : Tickets x) : (if i.2.val<e then 0 else 2) ≤ 2 := by split <;> omega
  refine ⟨⟨fun i => ⟨Nat.zero_le _,Nat.lt_succ_self _,i.1.isLt⟩,
    fun i => ⟨Nat.le_succ _,(b i).trans (Nat.le_succ _)⟩,fun _ => h⟩,
    fun i => ⟨rfl,b i⟩,?_,fun _ k => (k rfl).elim⟩
  intro i
  change i.1.val+1-i.1.val≤s.time d
  have := strict_span s d
  omega

theorem daily_level (d e : ℕ) (x : Fin T → ℕ) (t : Fin T) :
    (daily d e x).level (Gap.all _) t.val=d*x t := Gap.short_level d 2 x t

theorem daily_count (d e : ℕ) (x : Fin T → ℕ) :
    (daily d e x).count = ∑ t,x t := (Gap.shortRow d 2 x).count_net

theorem daily_stops (d e : ℕ) (x : Fin T → ℕ) (p : (daily d e x).Pick) :
    (daily d e x).stops p T 0 ≤ d*e := by
  let u := univ.filter fun i : Tickets x => i.1.val+1=T ∧ i.2.val<e
  have g : u.card≤e := by
    apply le_trans _ (card_range e).le
    apply card_le_card_of_injOn (fun i : Tickets x => i.2.val)
    · exact fun i h => mem_range.mpr (mem_filter.mp h).2.2
    rintro ⟨a,i⟩ hx ⟨b,j⟩ hy eq
    have h : a.val+1=T := (mem_filter.mp hx).2.1
    have l : b.val+1=T := (mem_filter.mp hy).2.1
    have f : a=b := Fin.ext (by omega)
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext eq)
  apply le_trans _ (Nat.mul_le_mul_left d g)
  rw [mul_comm d,← smul_eq_mul,← sum_const,sum_filter]
  unfold Net.stops Net.eval
  apply sum_le_sum
  intro i _
  change (if p i then (if i.1.val+1=T ∧ (if i.2.val<e then 0 else 2)≤0 then d else 0)
    else 0) ≤ if i.1.val+1=T ∧ i.2.val<e then d else 0
  split_ifs <;> omega

end
end Twin.Seam

