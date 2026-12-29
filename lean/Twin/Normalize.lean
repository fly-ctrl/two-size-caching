import Twin.Grid

namespace Twin.Gap

theorem normalize {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ g p q : ℕ, 0 < g ∧ 0 < p ∧ 0 < q ∧ a = g*p ∧ b = g*q ∧ Nat.Coprime p q := by
  have h := Nat.gcd_pos_of_pos_left b ha
  exact ⟨_,_,_,h,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) h,
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) h,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm,Nat.coprime_div_gcd_div_gcd h⟩

theorem unpack {u H : ℤ} {g a b D p : ℕ} (hg : 0 < g) (hD : 0 < D)
    (h : ((D*p:ℕ):ℤ)*((↑(g*a:ℕ)*u) % ↑(g*b:ℕ)) ≤ (D:ℤ)*g*H) :
    p*((a*u)%b) ≤ H := by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc (g:ℤ),
    Int.mul_emod_mul_of_pos _ _ (Int.ofNat_lt.mpr hg)] at h
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℤ)*g by positivity)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

theorem distribute {s : Spec} {δ u v : ℤ} (a : Admits s δ u v) (hδ : 0 < δ) :
    ∃ D p q : ℕ, 0 < D ∧ 0 < p ∧ 0 < q ∧ s.x = D*p ∧ s.y = D*q ∧
      ∃ X Y : ℕ → ℤ,
        (∀ i < p*q, 0 ≤ s.a*X i + s.b*Y i) ∧
        0 < s.a*X (p*q-1) + s.b*Y (p*q-1) ∧
        (∀ r < p, slice p r (p*q) X = u) ∧
        (∀ r < q, slice q r (p*q) Y = v) := by
  obtain ⟨g,m,n,hg,hm,hn,l,r,c⟩ := normalize s.ha s.hb
  obtain ⟨D,p,q,hD,hp,hq,x,y,k⟩ := normalize s.hx s.hy
  let H : ℤ := (p:ℤ)*m*u + (q:ℤ)*n*v
  have e : (s.scale:ℤ)*δ = (D:ℤ)*g*H := by
    calc
      _ = (s.x:ℤ)*s.a*u + (s.y:ℤ)*s.b*v := by
        rw [a.cost,Spec.scale,Spec.x,Spec.y]
        push_cast
        ring
      _ = _ := by
        rw [x,y,l,r]
        push_cast
        unfold H
        ring
  have Hpos : 0 < H := by
    apply pos_of_mul_pos_right _ (show 0 ≤ (D:ℤ)*g by positivity)
    rw [← e]
    exact mul_pos (Int.ofNat_lt.mpr s.scale_pos) hδ
  have h₁ : p*((m*u)%n) ≤ H := by
    apply unpack hg hD
    rw [← l,← r,← x,← e,Spec.scale,Spec.x,Nat.cast_mul,Nat.cast_mul]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left a.small (show (0:ℤ) ≤ s.b by positivity)
  have h₂ : q*((n*v)%m) ≤ H := by
    apply unpack hg hD
    rw [← r,← l,← y,← e,Spec.scale,Spec.y,Nat.cast_mul,Nat.cast_mul]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left a.large (show (0:ℤ) ≤ s.a by positivity)
  obtain ⟨X,Y,t,z,f,b⟩ := spread hp hq hm hn c k Hpos rfl h₁ h₂
  refine ⟨D,p,q,hD,hp,hq,x,y,X,Y,?_,?_,f,b⟩
  · intro i hi
    rw [l,r,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← mul_add]
    exact mul_nonneg (by positivity) (t i hi)
  · rw [l,r,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← mul_add]
    exact mul_pos (by positivity) z

end Twin.Gap
