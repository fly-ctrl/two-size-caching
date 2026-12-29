import Twin.BinaryParse
import Twin.PaceCeiling

namespace Twin.Binary
open Finset Poly
section

open Pace.RAM
variable {D D' : Type} {R : D → Env} {S : D' → Env}

theorem rise (n : ℕ) :
    (n+1).log2=n.log2+if 1<n+1 ∧ binary (n+1) then 1 else 0 := by
  cases n with
  | zero => simp;rfl
  | succ n =>
    have p : (n+1)≠0 := by omega
    have z : (n+1+1)≠0 := by omega
    split
    · next b =>
      obtain ⟨d,e⟩ := (binary_iff _).mp b.2
      cases d with
      | zero => rw [pow_zero] at e;omega
      | succ d =>
        have a : (n+1).log2=d := (Nat.log2_eq_iff p).mpr
          ⟨by rw [pow_succ] at e;omega, by omega⟩
        rw [a,e,Nat.log2_two_pow]
    · next b =>
      rw [add_zero]
      apply (Nat.log2_eq_iff z).mpr
      have h := (Nat.log2_eq_iff p).mp rfl
      refine ⟨by omega,?_⟩
      by_contra! l
      exact b ⟨by omega,(binary_iff _).mpr ⟨_,Nat.le_antisymm (by omega) l⟩⟩

theorem log_count (n : ℕ) :
    (∑ i : Fin n, if 1<i.val+1 ∧ binary (i.val+1) then 1 else 0)=n.log2 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Fin.sum_univ_castSucc,rise n]
    simp only [Fin.val_castSucc,Fin.val_last,h]

variable {n k : D → ℕ}
theorem log_term (a : Easy R n) : Easy R (fun x => (n x).log2) := by
  simp only [← log_count]
  apply a.collect
  intro T V p _ i e
  exact (((num _ 1).lt e.succ).and (binary_fast e.succ)).bit

end
end Twin.Binary
