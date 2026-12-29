import Twin.Coins

namespace Twin.Gap
noncomputable section

def unitFee (s : Spec) := Nat.gcd s.ca s.cb

def cadence (s : Spec) := Nat.gcd (s.b / gapUnit s * s.ca) (s.a / gapUnit s * s.cb)

theorem reduced (s : Spec) :
    let g := gapUnit s
    0 < g ∧ s.a = g*(s.a/g) ∧ s.b = g*(s.b/g) ∧
      Nat.Coprime (s.a/g) (s.b/g) ∧ 0 < s.a/g ∧ 0 < s.b/g := by
  have pos := Nat.gcd_pos_of_pos_left s.b s.ha
  exact ⟨pos,(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm,Nat.coprime_div_gcd_div_gcd pos,
    Nat.div_pos (Nat.le_of_dvd s.ha (Nat.gcd_dvd_left _ _)) pos,
    Nat.div_pos (Nat.le_of_dvd s.hb (Nat.gcd_dvd_right _ _)) pos⟩

theorem coin_iff (s : Spec) (δ : ℤ) :
    Spectrum s δ ↔ Coin s.ca (cadence s) (↑(s.a / gapUnit s:ℕ)*δ) ∧
      Coin s.cb (cadence s) (↑(s.b / gapUnit s:ℕ)*δ) := by
  obtain ⟨hg,e,f,c,_⟩ := reduced s
  exact coins s hg e f c δ

theorem multiple {s : Spec} {δ : ℕ} (a : Spectrum s δ) : unitFee s ∣ δ := by
  obtain ⟨u,v,t⟩ := a
  have j : (unitFee s:ℤ) ∣ (δ:ℤ) := by
    rw [t.cost]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left s.ca s.cb) _
    · exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right s.ca s.cb) _
  exact_mod_cast j

theorem cadence_mem (s : Spec) : Spectrum s (cadence s) := by
  rw [coin_iff]
  have c (t n : ℕ) : Coin t (cadence s) (n*(cadence s:ℤ)) :=
    ⟨0,n,le_rfl,by positivity,by ring⟩
  exact ⟨c _ _,c _ _⟩

theorem short_search (s : Spec) :
    unitFee s ∣ least s ∧ least s ≤ cadence s ∧
      cadence s ∣ (s.a / gapUnit s)*(s.b / gapUnit s)*unitFee s := by
  obtain ⟨_,_,_,_,_,p⟩ := reduced s
  have d : 0 < cadence s := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos p s.hca)
  refine ⟨multiple (minimum s).2,minimal d (cadence_mem s),?_⟩
  unfold unitFee
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  · rw [mul_comm _ (s.b / gapUnit s),mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

theorem search_bound (s : Spec) :
    ∃ t, 0 < t ∧ t ≤ (s.a/gapUnit s)*(s.b/gapUnit s) ∧ least s = t*unitFee s := by
  obtain ⟨⟨t,e⟩,l,p⟩ := short_search s
  have a := Nat.gcd_pos_of_pos_left s.cb s.hca
  have b := reduced s
  have f : 0 < unitFee s := a
  have g : least s ≤ (s.a/gapUnit s)*(s.b/gapUnit s)*unitFee s :=
    l.trans (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos b.2.2.2.2.1 b.2.2.2.2.2) a) p)
  rw [mul_comm] at e
  rw [e,mul_le_mul_iff_left₀ f] at g
  exact ⟨t,Nat.pos_of_mul_pos_right (e ▸ (minimum s).1 : 0 < t*unitFee s),g,e⟩

end
end Twin.Gap
