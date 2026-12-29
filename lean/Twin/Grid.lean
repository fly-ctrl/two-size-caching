import Twin.Signed

namespace Twin.Gap
open Finset

theorem grid {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (co : Nat.Coprime p q)
    (S : ℕ → ℕ → ℤ) {r : ℕ} (hr : r < p) :
    slice p r (p*q) (fun i => S (i%p) (i%q)) = ∑ j ∈ range q, S r j := by
  rw [slice,← sum_filter]
  apply sum_bij (fun i _ => i % q)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt i hq)
  · intro i hi j hj eq
    obtain ⟨u,x⟩ := mem_filter.mp hi
    obtain ⟨v,y⟩ := mem_filter.mp hj
    have a : i ≡ j [MOD p] := x.trans y.symm
    have b : i ≡ j [MOD q] := eq
    have m := Nat.chineseRemainder_modEq_unique co a b
    have n := Nat.chineseRemainder_modEq_unique co (Nat.ModEq.refl j (n:=p))
      (Nat.ModEq.refl j (n:=q))
    exact (m.trans n.symm).eq_of_lt_of_lt (mem_range.mp u) (mem_range.mp v)
  · intro j hj
    let w := Nat.chineseRemainder co r j
    have u : w.val%p = r := (show w.val%p = r%p from w.2.1).trans (Nat.mod_eq_of_lt hr)
    have x : w.val < p*q := Nat.chineseRemainder_lt_mul co r j hp.ne' hq.ne'
    have g : w.val%q = j%q := w.2.2
    exact ⟨w.val,mem_filter.mpr ⟨mem_range.mpr x,u⟩,g.trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩
  · intro i hi
    rw [(mem_filter.mp hi).2]

theorem corner {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (p*q-1)%p = p-1 := by
  have e : p*q-1 = (p-1)+p*(q-1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.mul_le_mul_left p hq
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : p-1 < p)]

theorem spread {a b p q : ℕ} {u v H : ℤ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (cop : Nat.Coprime a b) (co : Nat.Coprime p q)
    (hs : 0 < H) (sz : H = p*(a:ℤ)*u + q*(b:ℤ)*v)
    (row : p * ((a*u)%b) ≤ H) (col : q * ((b*v)%a) ≤ H) :
    ∃ X Y : ℕ → ℤ,
      (∀ i < p*q, 0 ≤ a*X i + b*Y i) ∧
      0 < a*X (p*q-1) + b*Y (p*q-1) ∧
      (∀ r < p, slice p r (p*q) X = u) ∧
      (∀ r < q, slice q r (p*q) Y = v) := by
  obtain ⟨X,Y,f,h,r,c⟩ := signed hp hq ha hb cop hs sz row col
  refine ⟨fun i => X (i%p) (i%q), fun i => Y (i%p) (i%q), ?_,?_,?_,?_⟩
  · exact fun i _ => f _ (Nat.mod_lt _ hp) _ (Nat.mod_lt _ hq)
  · have e : (p*q-1)%q = q-1 := by rw [mul_comm p q]; exact corner hq hp
    simpa only [corner hp hq,e] using h
  · exact fun i hi => (grid hp hq co X hi).trans (r i hi)
  · intro j hj
    rw [mul_comm p q]
    exact (grid hq hp co.symm (fun x y => Y y x) hj).trans (c j hj)
end Twin.Gap
