import Twin.Margins

namespace Twin.Gap
open Finset

theorem supply {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r c : ℕ → ℤ)
    (eq : ∑ i ∈ range p, r i = ∑ j ∈ range q, c j) :
    ∃ Z : ℕ → ℕ → ℤ, (∀ i, ∑ j ∈ range q, Z i j = r i) ∧
                       (∀ j, ∑ i ∈ range p, Z i j = c j) := by
  let tot := ∑ i ∈ range p, r i
  let z := fun i j => (if j = 0 then r i else 0) + (if i = 0 then c j else 0) -
    (if i = 0 then (if j = 0 then tot else 0) else 0)
  refine ⟨z,?_,?_⟩
  · intro i
    by_cases a : i = 0 <;>
      simp [z,a,sum_sub_distrib,sum_add_distrib,hq,tot,eq]
  · intro j
    by_cases a : j = 0 <;>
      simp [z,a,sum_sub_distrib,sum_add_distrib,hp,tot]

theorem signed {a b p q : ℕ} {u v H : ℤ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (cop : Nat.Coprime a b) (hs : 0 < H)
    (sz : H = p*(a:ℤ)*u + q*(b:ℤ)*v)
    (row : p * ((a*u)%b) ≤ H) (col : q * ((b*v)%a) ≤ H) :
    ∃ X Y : ℕ → ℕ → ℤ,
      (∀ i < p, ∀ j < q, 0 ≤ a*X i j + b*Y i j) ∧
      0 < a*X (p-1) (q-1) + b*Y (p-1) (q-1) ∧
      (∀ i < p, ∑ j ∈ range q, X i j = u) ∧
      (∀ j < q, ∑ i ∈ range p, Y i j = v) := by
  obtain ⟨S,n,h,totals,r,c⟩ := margins hp hq ha hb hs sz row col
  let A := Nat.gcdA a b
  let D := Nat.gcdB a b
  have e : 1 = (a:ℤ)*A + b*D := by
    simpa [cop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a b
  have i' (i) : ∃ z : ℤ, i < p → (∑ j ∈ range q, A*S i j) + b*z = u := by
    by_cases hi : i < p
    · obtain ⟨t,w⟩ := r i hi
      refine ⟨D*u-A*t,fun _ => ?_⟩
      rw [← mul_sum,w]
      linarith [congrArg (fun k : ℤ => k*u) e]
    exact ⟨0,fun g => (hi g).elim⟩
  have j' (j) : ∃ z : ℤ, j < q → (∑ i ∈ range p, D*S i j) - a*z = v := by
    by_cases hj : j < q
    · obtain ⟨t,w⟩ := c j hj
      refine ⟨D*t-A*v,fun _ => ?_⟩
      rw [← mul_sum,w]
      linarith [congrArg (fun k : ℤ => k*v) e]
    exact ⟨0,fun g => (hj g).elim⟩
  choose U hU using i'
  choose V hV using j'
  have m := sum_congr (s₁:=range p) rfl (fun i hi => hU i (mem_range.mp hi))
  have k := sum_congr (s₁:=range q) rfl (fun j hj => hV j (mem_range.mp hj))
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at m
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at k
  simp_rw [← mul_sum] at m k
  rw [sum_comm (s:=range q)] at k
  have cancel : ∑ i ∈ range p, U i = ∑ j ∈ range q, V j := by
    rw [totals] at m k
    apply mul_left_cancel₀ (show (a:ℤ)*(b:ℤ) ≠ 0 by positivity)
    linarith [congrArg (fun w : ℤ => w*H) e,congrArg (fun w : ℤ => w*a) m,
      congrArg (fun w : ℤ => w*b) k]
  obtain ⟨Z,rZ,cZ⟩ := supply hp hq U V cancel
  refine ⟨fun i j => A*S i j + b*Z i j,fun i j => D*S i j - a*Z i j,?_,?_,?_,?_⟩
  · intro i hi j hj
    linarith [n i hi j hj,congrArg (fun w : ℤ => w*S i j) e]
  · linarith [congrArg (fun w : ℤ => w*S (p-1) (q-1)) e]
  · intro i hi
    rw [sum_add_distrib,← mul_sum _ _ (b:ℤ),rZ]
    exact hU i hi
  · intro j hj
    rw [sum_sub_distrib,← mul_sum _ _ (a:ℤ),cZ]
    exact hV j hj
end Twin.Gap
