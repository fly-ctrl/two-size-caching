import Twin.Sharp

/-! A two-generator characterization without unknown differences in copy counts. -/
namespace Twin.Gap

def Coin (A D : ℕ) (z : ℤ) : Prop :=
  ∃ r c : ℤ, 0 ≤ r ∧ 0 ≤ c ∧ z = A*r + D*c

theorem split_coin {a b A B D : ℕ} {δ u v : ℤ}
    (hb : 0 < b) (hd : 0 < D) (p : D ∣ b*A) (q : D ∣ a*B)
    (h : δ = A*u+B*v) (e : (A:ℤ)*((a*u)%b) ≤ a*δ) :
    Coin A D (a*δ) := by
  let r := ((a:ℤ)*u)%b
  have i : (D:ℤ) ∣ b*(A:ℤ) := by exact_mod_cast p
  have j : (D:ℤ) ∣ a*(B:ℤ) := by exact_mod_cast q
  have y : (a:ℤ)*δ-A*r = b*A*(a*u/b) + a*B*v := by
    rw [h]
    have z := congrArg (fun m : ℤ => (A:ℤ)*m) (Int.emod_add_mul_ediv (a*u) b)
    unfold r
    linarith only [z]
  obtain ⟨w,hw⟩ := (show (D:ℤ) ∣ a*δ-A*r by
    rw [y]
    exact dvd_add (dvd_mul_of_dvd_left i _) (dvd_mul_of_dvd_left j _))
  refine ⟨r,w,Int.emod_nonneg _ (by omega),?_,by omega⟩
  exact Int.nonneg_of_mul_nonneg_right (hw ▸ sub_nonneg.mpr e) (by omega)

theorem join_coin {a b : ℕ} {h j w r : ℤ}
    (e : (a:ℤ)*h + b*j = 1) (p : 0 ≤ r) :
    (a*(h*r+b*w))%b ≤ r := by
  have y : a*(h*r+b*w) = r + b*(a*w-j*r) := by
    linarith only [congrArg (fun t => t*r) e]
  rw [y,Int.add_mul_emod_self_left]
  exact mod_lower p _

theorem scaled {a b g A : ℕ} {δ u : ℤ} (hg : 0 < g) :
    (A:ℤ)*((↑(g*a:ℕ)*u)%↑(g*b:ℕ)) ≤ ↑(g*a:ℕ)*δ ↔
    (A:ℤ)*((a*u)%b) ≤ a*δ := by
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc (g:ℤ) (a:ℤ) u,
    Int.mul_emod_mul_of_pos _ _ (Int.ofNat_lt.mpr hg),mul_left_comm,mul_assoc,
    mul_le_mul_iff_right₀ (Int.ofNat_lt.mpr hg)]

theorem coins (s : Spec) {g a b : ℕ} (hg : 0 < g) (e : s.a = g*a) (f : s.b = g*b)
    (ab : Nat.Coprime a b) (δ : ℤ) :
    let D := Nat.gcd (b*s.ca) (a*s.cb)
    Spectrum s δ ↔ Coin s.ca D (a*δ) ∧ Coin s.cb D (b*δ) := by
  intro D
  have ha : 0 < a := by have := s.ha; by_contra! h; simp [show a = 0 by omega] at e; omega
  have hb : 0 < b := by have := s.hb; by_contra! h; simp [show b = 0 by omega] at f; omega
  have hd := Nat.gcd_pos_of_pos_left (a*s.cb) (Nat.mul_pos hb s.hca)
  constructor
  · rintro ⟨u,v,c⟩
    have x := c.small
    have y := c.large
    rw [e,f,scaled hg] at x y
    exact ⟨split_coin hb hd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) c.cost x,
      split_coin ha hd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        (c.cost.trans (add_comm _ _)) y⟩
  · rintro ⟨⟨r,c,hr,hc,l⟩,⟨t,d,ht,hj,m⟩⟩
    let h := Nat.gcdA a b
    let j := Nat.gcdB a b
    let i := Nat.gcdA (b*s.ca) (a*s.cb)
    let o := Nat.gcdB (b*s.ca) (a*s.cb)
    have one : (a:ℤ)*h + b*j = 1 :=
      (Nat.gcd_eq_gcd_ab _ _).symm.trans (by rw [ab.gcd_eq_one,Nat.cast_one])
    have two : (D:ℤ) = b*s.ca*i + a*s.cb*o := by
      simpa only [Nat.cast_mul] using Nat.gcd_eq_gcd_ab (b*s.ca) (a*s.cb)
    let w := h*c+j*d
    refine ⟨h*r+b*(i*w),j*t+a*(o*w),?_,?_,?_⟩
    · have eq : δ = s.ca*(h*r)+s.cb*(j*t)+D*w := by
        unfold w
        linarith only [congrArg (fun x => x*h) l,congrArg (fun x => x*j) m,
          congrArg (fun x => x*δ) one]
      rw [eq,two]
      ring
    · rw [e,f,scaled hg,l]
      exact (mul_le_mul_of_nonneg_left (join_coin one hr) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [e,f,scaled hg,m]
      exact (mul_le_mul_of_nonneg_left (join_coin ((add_comm _ _).trans one) ht)
        (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end Twin.Gap
