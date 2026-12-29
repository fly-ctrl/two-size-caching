import Twin.TwoPlans

namespace Twin.Gap
open Pair

structure Contrast (s : Spec) (δ : ℕ) (A : Pair) (T : ℕ) : Prop where
  time : 0 < T
  ok : Straight A.work s T
  charge : A.work.gain s A.red = A.work.gain s A.blue + δ
  rows : ∀ t < T, A.work.level A.blue t ≤ A.work.level A.red t
  last : A.work.level A.blue (T-1) < A.work.level A.red (T-1)

theorem realize {s : Spec} {δ : ℕ} (ok : Spectrum s δ) (h : 0 < δ) :
    ∃ (A : Pair) (T : ℕ), Contrast s δ A T := by
  obtain ⟨u,v,c⟩ := ok
  obtain ⟨D,p,q,hD,hp,hq,x,y,X,Y,g,z,f,t⟩ := distribute c (Int.ofNat_lt.mpr h)
  obtain ⟨l,b,r,w⟩ := decompose hp X f
  obtain ⟨m,a,i,j⟩ := decompose hq Y t
  let A := terms s.a p D l
  let B := terms s.b q D m
  let Q := A.add B
  let T := D*(p*q)
  have tt : 0 < T := by unfold T; positivity
  have step (k : ℕ) (hk : k < T) :
      (Q.work.level Q.red k:ℤ) - Q.work.level Q.blue k =
       s.a*X (k/D) + s.b*Y (k/D) := by
    have lt : k / D < p*q := (Nat.div_lt_iff_lt_mul hD).mpr (by rwa [mul_comm _ D])
    change Q.test (fun e => if e.l ≤ k ∧ k < e.r then e.d else 0) = _
    rw [show Q = (terms s.a p D l).add (terms s.b q D m) by rfl,
        add_test,load _ _ _ hD,load _ _ _ hD,w,j,if_pos lt,if_pos lt]
  refine ⟨Q,T,tt,?_,?_,?_,?_⟩
  · exact straight_add
      (regular l (Or.inl rfl : s.size s.a) (s.time_a.trans x) hp hD b)
      (regular m (Or.inr rfl : s.size s.b) (s.time_b.trans y) hq hD a)
  · have q' : Q.test (fun e => s.fee e.d) = δ := by
      rw [show Q = (terms s.a p D l).add (terms s.b q D m) by rfl,add_test,payoff,payoff,
        r,i,s.fee_a,s.fee_b]
      exact c.cost.symm
    change (Q.work.gain s Q.red:ℤ) - Q.work.gain s Q.blue = δ at q'
    omega
  · intro k hk
    have lt : k / D < p*q := (Nat.div_lt_iff_lt_mul hD).mpr (by rwa [mul_comm _ D])
    have e := step k hk
    have := g _ lt
    omega
  · have e := step (T-1) (by omega)
    have top : (T-1)/D = p*q-1 := by
      have up : (T-1)/D < p*q := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; omega)
      have low : p*q-1 ≤ (T-1)/D := by
        rw [Nat.le_div_iff_mul_le hD, Nat.sub_mul,one_mul,mul_comm _ D]
        omega
      omega
    rw [top] at e
    omega

def gapUnit (s : Spec) := Nat.gcd s.a s.b

theorem divisible {N : Net} {s : Spec} {T : ℕ} (a : Straight N s T)
    (P : N.Pick) (t : ℕ) : gapUnit s ∣ N.level P t := by
  apply Finset.dvd_sum
  intro i _
  dsimp only
  split_ifs <;> try exact dvd_zero _
  rcases a.good.sizes i with h|h
  · rw [h]
    exact Nat.gcd_dvd_left _ _
  rw [h]
  exact Nat.gcd_dvd_right _ _

theorem Contrast.space {s : Spec} {δ T : ℕ} {A : Pair} (a : Contrast s δ A T) :
    A.work.level A.blue (T-1) + gapUnit s ≤ A.work.level A.red (T-1) := by
  have h := a.last
  have f := Nat.le_of_dvd (Nat.sub_pos_of_lt a.last) (Nat.dvd_sub
    (divisible a.ok A.red (T-1)) (divisible a.ok A.blue (T-1)))
  omega

end Twin.Gap
