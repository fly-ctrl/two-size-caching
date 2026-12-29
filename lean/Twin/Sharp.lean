import Twin.PanelLP

namespace Twin.Gap
noncomputable section
open Line

theorem unitSmall (s : Spec) : Spectrum s s.ca := by
  refine ⟨1,0,?_,?_,?_⟩
  · ring
  · simp only [mul_one]
    rw [mul_comm (s.a:ℤ) (s.ca:ℤ)]
    exact mul_le_mul_of_nonneg_left (mod_lower (by positivity) _) (by positivity)
  · simp
    positivity

theorem unitLarge (s : Spec) : Spectrum s s.cb := by
  refine ⟨0,1,?_,?_,?_⟩
  · ring
  · simp
    positivity
  · simp only [mul_one]
    rw [mul_comm (s.b:ℤ) (s.cb:ℤ)]
    exact mul_le_mul_of_nonneg_left (mod_lower (by positivity) _) (by positivity)

open Classical in
def least (s : Spec) : ℕ := Nat.find
  (show ∃ n : ℕ, 0 < n ∧ Spectrum s n from ⟨s.ca,s.hca,unitSmall s⟩)

theorem minimum (s : Spec) : 0 < least s ∧ Spectrum s (least s) := by
  classical
  exact Nat.find_spec (show ∃ n : ℕ, 0 < n ∧ Spectrum s n from ⟨s.ca,s.hca,unitSmall s⟩)

theorem minimal {s : Spec} {n : ℕ} (h : 0 < n) (g : Spectrum s n) : least s ≤ n := by
  classical
  exact Nat.find_min' (show ∃ n : ℕ, 0 < n ∧ Spectrum s n from ⟨s.ca,s.hca,unitSmall s⟩) ⟨h,g⟩

theorem bound (s : Spec) : least s ≤ min s.ca s.cb :=
  le_min (minimal s.hca (unitSmall s)) (minimal s.hcb (unitLarge s))

theorem strict {s : Spec} {x y : ℕ} (g : Spectrum s ((x:ℤ)-y)) (h : y < x) :
    y + least s ≤ x := by
  rw [← Nat.cast_sub h.le] at g
  have := minimal (Nat.sub_pos_of_lt h) g
  omega

theorem fault (s : Spec) (h : s.ca = 1) : least s = 1 := by
  have p := (minimum s).1
  have q := bound s
  omega

theorem bit (s : Spec) (h : s.ca = s.a) (g : s.cb = s.b) :
    least s = gapUnit s := by
  have p := Nat.gcd_pos_of_pos_left s.b s.ha
  have eq : (gapUnit s:ℤ) = s.a*Nat.gcdA s.a s.b + s.b*Nat.gcdB s.a s.b :=
    Nat.gcd_eq_gcd_ab _ _
  apply le_antisymm
  · apply minimal p
    refine ⟨Nat.gcdA s.a s.b,Nat.gcdB s.a s.b,?_,?_,?_⟩
    · rwa [h,g]
    · rw [h]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Int.add_mul_emod_self_left _ _ (Nat.gcdB s.a s.b),← eq]
      exact mod_lower (by positivity) _
    · rw [g]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Int.add_mul_emod_self_left _ _ (Nat.gcdA s.a s.b),add_comm,← eq]
      exact mod_lower (by positivity) _
  · obtain ⟨pos,u,v,c⟩ := minimum s
    apply Nat.le_of_dvd pos
    have e := c.cost
    rw [h,g] at e
    have a : (gapUnit s:ℤ) ∣ (s.a:ℤ) := by exact_mod_cast Nat.gcd_dvd_left s.a s.b
    have b : (gapUnit s:ℤ) ∣ (s.b:ℤ) := by exact_mod_cast Nat.gcd_dvd_right s.a s.b
    have j : (gapUnit s:ℤ) ∣ (least s:ℤ) := by
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
    exact_mod_cast j

namespace Panel
variable {s : Spec} {k δ T : ℕ} {N : Net} {R F : N.Pick}
variable (a : Panel s k δ T N R F)
include a

theorem red_fit : (N.splitLine 2).Fits R (k*s.L) :=
  (a.order.split_fit R).mp (a.safe fun t h => (a.full t h).le)

theorem blue_fit : (N.splitLine 2).Fits F (k*s.L) :=
  (a.order.split_fit F).mp (a.safe a.fits)

theorem red_upper (x) (h : (N.splitLine 2).LP (k*s.L) x) :
    (N.splitLine 2).profit s x ≤ N.gain s R := (a.tight_row h).1

theorem shortfall (p : N.Pick) (h : (N.splitLine 2).Fits p (k*s.L)) :
    N.gain s p + least s ≤ N.gain s R ∨
    (N.gain s p = N.gain s R ∧ k*s.L < N.load p T 1 + s.L) := by
  have i := a.order.word
  obtain ⟨u,w⟩ := a.tight_row (((N.splitLine 2).binary _).mpr h)
  rw [i.binary_profit,Nat.cast_le] at u w
  change N.gain s p ≤ N.gain s R at u
  rcases u.eq_or_lt with h'|h'
  · refine Or.inr ⟨h',a.low _ ?_⟩
    have pos := a.pos
    have z := w h'.ge (T-1) (by omega)
    rwa [Net.across_units,Nat.cast_inj] at z
  exact Or.inl (Gap.strict (i.path_spectrum a.red_fit h a.red_upper) h')

end Panel

theorem characterize (s : Spec) {δ : ℕ} (h : 0 < δ) :
    Spectrum s δ ↔ ∃ (N : Net) (k : ℕ) (R F : N.Pick),
      let L := N.splitLine 2
      L.Word s ∧ L.Fits R (k*s.L) ∧ L.Fits F (k*s.L) ∧
      L.value s R = L.value s F + δ ∧
      ∀ x, L.LP (k*s.L) x → L.profit s x ≤ L.value s R := by
  constructor
  · intro v
    obtain ⟨k,T,a⟩ := available v h
    obtain ⟨N,R,F,g⟩ := a k le_rfl
    exact ⟨N,k,R,F,g.order.word,g.red_fit,g.blue_fit,g.cost,g.red_upper⟩
  · rintro ⟨N,k,R,F,a,b,c,e,z⟩
    have q := a.path_spectrum b c z
    rwa [e,Nat.cast_add,add_comm,add_sub_cancel_right] at q

end
end Twin.Gap
