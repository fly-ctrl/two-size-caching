import Twin.CoinBounds

/-! A verified arithmetic decision procedure using two extended gcd computations. -/
namespace Twin.Gap
def digit (A D : ℕ) (z : ℤ) : ℤ :=
  let g := Nat.gcd A D
  (z * Nat.gcdA A D / g) % ↑(D/g:ℕ)

def testCoin (A D : ℕ) (z : ℤ) : Bool :=
  let w := z-A*digit A D z
  decide (0 ≤ w ∧ (D:ℤ) ∣ w)

theorem testCoin_spec {A D : ℕ} (z : ℤ) (hA : 0 < A) (hD : 0 < D) :
    testCoin A D z = true ↔ Coin A D z := by
  let g := Nat.gcd A D
  let n := D/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left D hA
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_right A D)) hg
  have e : (g:ℤ)*n = D := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A D)
  simp only [testCoin,decide_eq_true_eq]
  constructor
  · rintro ⟨p,c,t⟩
    refine ⟨digit A D z,c,Int.emod_nonneg _ (show (n:ℤ) ≠ 0 by omega),?_,by omega⟩
    exact Int.nonneg_of_mul_nonneg_right (t ▸ p) (by omega)
  · rintro ⟨r,c,pr,pc,b⟩
    let i := Nat.gcdA A D
    let o := Nat.gcdB A D
    have u : (g:ℤ) = A*i + D*o := Nat.gcd_eq_gcd_ab A D
    have t : z * i = g * (r + n*(c*i-o*r)) := by
      linarith only [congrArg (fun v => v*r) u,congrArg (fun v => v*i) b,
        congrArg (fun v => v*(c*i-o*r)) e]
    have w : digit A D z = r % (n:ℤ) := by
      change (z*i/g) % (n:ℤ) = _
      rw [t,Int.mul_ediv_cancel_left _ (by omega),Int.add_mul_emod_self_left]
    rw [w]
    refine ⟨sub_nonneg.mpr ?_,?_⟩
    · rw [b]
      exact (mul_le_mul_of_nonneg_left (mod_lower pr n) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    obtain ⟨v,h⟩ : (g:ℤ) ∣ (A:ℤ) := by exact_mod_cast Nat.gcd_dvd_left A D
    refine ⟨c+v*(r/n),?_⟩
    linarith only [b,congrArg (fun x : ℤ => x*A) (Int.emod_add_mul_ediv r n),
      congrArg (fun x : ℤ => x*n*(r/n)) h,congrArg (fun x : ℤ => x*v*(r/n)) e]

def accepts (s : Spec) (δ : ℤ) :=
  testCoin s.ca (cadence s) (↑(s.a / gapUnit s:ℕ)*δ) &&
    testCoin s.cb (cadence s) (↑(s.b / gapUnit s:ℕ)*δ)

theorem accepts_spec (s : Spec) (δ : ℤ) : accepts s δ = true ↔ Spectrum s δ := by
  obtain ⟨_,_,_,_,_,p⟩ := reduced s
  have d : 0 < cadence s := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos p s.hca)
  rw [accepts,Bool.and_eq_true,testCoin_spec _ s.hca d,testCoin_spec _ s.hcb d,coin_iff]

end Twin.Gap
