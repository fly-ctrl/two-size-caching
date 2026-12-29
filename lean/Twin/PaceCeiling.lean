import Twin.PacePower

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

theorem sum_power (n : ℕ) (h : 0<n) :
    (∑ i : Fin (2*n+1), if n<i.val ∧ binary i.val then i.val else 0)=upperBit n := by
  let y : Fin (2*n+1) := ⟨upperBit n,Nat.lt_succ_of_le (bit_bound h)⟩
  have w (i : Fin (2*n+1)) : n<i.val ∧ binary i.val ↔ i=y :=
    (ceiling h (Nat.le_of_lt_succ i.isLt)).trans ⟨fun b=> Fin.ext b,fun b=>congrArg Fin.val b⟩
  simp only [w,sum_ite_eq',mem_univ,↓reduceIte]
  rfl

variable {n : D → ℕ}
theorem binary_fast (a : Easy R n) : Fast R (fun x => binary (n x)) := by
  unfold binary
  apply ((num R 0).lt a).and
  apply a.all
  intro T V p h j e
  exact ((h a).mod (((num V 2).mul e).add (num V 3))).zero.not

theorem nextPower (a : Easy R n) (p : ∀ x, 0<n x) :
    Easy R (fun x => upperBit (n x)) := by
  apply Easy.congr (g:=fun x => upperBit (n x))
    (f:=fun x => ∑ i : Fin (2*n x+1), if n x<i.val ∧ binary i.val then i.val else 0)
  · apply ((num R 2).mul a).succ.collect
    intro T V p h j e
    exact (((h a).lt e).and (binary_fast e)).ite e (num _ 0)
  exact fun x => sum_power _ (p x)

end RAM

end
end Twin.Pace
