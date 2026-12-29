import Twin.PolyCLoop

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

theorem count_le (a n : ℕ) : sumTo (fun i => if i+1≤a then 1 else 0) n=min a n := by
  induction n with
  | zero => simp [sum_zero]
  | succ n h =>
    rw [sum_succ,h]
    split <;> omega

theorem quotient (a b : ℕ) :
    sumTo (fun i => if b=0 then 0 else if (i+1)*b-a=0 then 1 else 0) a=a/b := by
  by_cases c : b=0
  · simp [c,sumTo]
  have p := Nat.pos_of_ne_zero c
  simp only [c,↓reduceIte,Nat.sub_eq_zero_iff_le,← Nat.le_div_iff_mul_le p]
  rw [count_le,min_eq_left (Nat.div_le_self _ _)]

variable {f g : Fun}
theorem Impl.div (a : Impl f) (b : Impl g) : Impl (fun x y => f x y/g x y) := by
  have d := ((((variable_at 0).add (num 1)).mul b.lift).sub a.lift).cond (num 1) (num 0)
  exact (a.sum (b.lift.cond (num 0) d)).congr fun x y => quotient (f x y) (g x y)

theorem Impl.mod (a : Impl f) (b : Impl g) : Impl (fun x y => f x y%g x y) :=
  (a.sub (b.mul (a.div b))).congr fun x y => by
    have h := Nat.div_add_mod (f x y) (g x y)
    omega

theorem Impl.bin (a : Impl f) (b : Impl g) (o : Op) :
    Impl (fun x y => o.apply (f x y) (g x y)) := by
  cases o with
  | add => exact a.add b
  | sub => exact a.sub b
  | mul => exact a.mul b
  | div => exact a.div b
  | mod => exact a.mod b

end Counter

end
end Twin.Poly

