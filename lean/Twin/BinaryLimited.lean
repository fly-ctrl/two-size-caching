import Twin.BinaryPower

namespace Twin.Binary
open Finset Poly
section

variable {D D' : Type} {R : D → Env} {S : D' → Env}
variable {n k : D → ℕ}

theorem capped (n k : ℕ) :
    (∑ i : Fin n, if i.val<2^k then 1 else 0) = min n (2^k) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,h]
    split <;> omega

theorem less_power (a : Easy R n) (b : Easy R k) : Fast R (fun x => n x < 2^k x) :=
  (a.zero.or ((log_term a).lt b)).congr fun x => by
    by_cases p : n x=0
    · simp [p]
    rw [Nat.log2_lt p]
    simp [p]

theorem clipped (a : Easy R n) (b : Easy R k) :
    Easy R (fun x => min (n x) (2^k x)) := by
  simp only [← capped]
  apply a.collect
  intro T V p h i e
  exact (less_power e (h b)).bit

theorem tested (a : Easy R n) (b : Easy R k) :
    Fast R (fun x => (n x).testBit (k x) = true) := by
  apply ((less_power a b).not.and (((a.div (clipped a b)).mod (num _ 2)).eq (num _ 1))).congr
  intro x
  by_cases p : n x < 2^k x
  · simp [p,Nat.testBit_lt_two_pow p]
  simp [p,min_eq_right (le_of_not_gt p),Nat.testBit_eq_decide_div_mod_eq]

theorem min_term (a : Easy R n) (b : Easy R k) :
    Easy R (fun x => min (n x) (k x)) :=
  ((a.le b).ite a b).congr fun _ => (min_def _ _).symm

end
end Twin.Binary
