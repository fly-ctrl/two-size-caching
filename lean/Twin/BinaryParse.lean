import Twin.BinaryIndex

namespace Twin.Binary
open Finset Poly Poly.Counter
section

theorem positional (n k : ℕ) :
    (∑ j : Fin k, if n.testBit j.val=true then 2^j.val else 0)=n%2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k h =>
    rw [Fin.sum_univ_castSucc,Nat.mod_pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last,h]
    simp only [Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq]
    split
    · next q => rw [q,mul_one]
    · next q =>
      have : n/2^k%2=0 := by omega
      rw [this,mul_zero]

theorem inverse (l : List ℕ) : parse (write l)=l := by
  obtain ⟨h,g,_⟩ := halves l
  rw [parse,h,g,unpack_pack,numbers]
  apply List.ext_getElem
  · simp [lengths]
  intro i _ r
  rw [List.getElem_ofFn]
  change readAt (lengths l) (digits l) i = _
  have p : (∑ j : Fin (cell (lengths l) i+1),
    if flag (digits l) (span (lengths l) i+j.val) then 2^j.val else 0)=
      ∑ j : Fin (cell (lengths l) i+1), if (cell l i).testBit j.val=true then 2^j.val else 0 :=
    sum_congr rfl fun j _ => if_congr (digit l i _ r (Nat.le_of_lt_succ j.isLt)) rfl rfl
  rw [readAt,p,positional,rangeSize,Nat.mod_eq_of_lt Nat.lt_log2_self]
  exact cell_get _ ⟨i,r⟩

theorem faithful : Function.Injective write := Function.LeftInverse.injective inverse

end
end Twin.Binary
