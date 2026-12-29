import Twin.Residue

/-! The arithmetic obstruction. Counts are signed. -/
namespace Twin.Gap
open Finset

structure Admits (s : Spec) (δ u v : ℤ) : Prop where
  cost : δ = s.ca*u + s.cb*v
  small : (s.ca:ℤ) * ((s.a*u) % s.b) ≤ s.a*δ
  large : (s.cb:ℤ) * ((s.b*v) % s.a) ≤ s.b*δ

def Spectrum (s : Spec) (δ : ℤ) := ∃ u v, Admits s δ u v

variable {I : Type} [Fintype I] (s : Spec) (d start : I → ℕ) (w : I → ℤ)

theorem exposure (sz : ∀ i, s.size (d i)) (f : ∀ t, 0 ≤ profile s d start w t)
    {a b : ℕ} (ab : ∀ i, d i = a ∨ d i = b) (ha : 0 < s.time a) :
    (s.time a:ℤ) * (((a:ℤ)*count d w a) % b) ≤ s.scale * bill s d w := by
  let T := ∑ i, (start i + s.time (d i))
  have h (i) : start i + s.time (d i) ≤ T := Finset.single_le_sum
    (f:=fun j => (start j + s.time (d j))) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [← total s d start w sz h,← slice_sum ha,← nsmul_eq_mul,
    ← card_range (s.time a),← sum_const,card_range]
  apply sum_le_sum
  intro r rmem
  obtain ⟨z,e⟩ := residue s d start w h ab (mem_range.mp rmem)
  have nn : 0 ≤ slice (s.time a) r T (profile s d start w) := by
    apply sum_nonneg
    intro i _
    split
    · exact f i
    · rfl
  have g := mod_lower nn b
  rw [e,Int.add_mul_emod_self_left] at g
  rwa [e]

theorem tally (sz : ∀ i, s.size (d i)) :
    bill s d w = s.ca * count d w s.a + s.cb * count d w s.b := by
  rw [bill,count,count,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases sz i with e|e
  · simp [e,s.hab.ne]
  · simp [e,s.hab.ne']

theorem law (sz : ∀ i, s.size (d i)) (c : conflict s d w) :
    Admits s (bill s d w) (count d w s.a) (count d w s.b) := by
  obtain ⟨t,f⟩ := c
  refine ⟨tally s d w sz,?_,?_⟩
  · have u := exposure s d t w sz f (a:=s.a) (b:=s.b) sz (by rw [s.time_a]; exact s.hx)
    rw [s.time_a,Spec.x,Spec.scale,Nat.cast_mul,Nat.cast_mul] at u
    apply le_of_mul_le_mul_left _ (Int.ofNat_lt.mpr s.hb)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using u
  · have u := exposure s d t w sz f (a:=s.b) (b:=s.a)
      (fun i => (sz i).symm) (by rw [s.time_b]; exact s.hy)
    rw [s.time_b,Spec.y,Spec.scale,Nat.cast_mul,Nat.cast_mul] at u
    apply le_of_mul_le_mul_left _ (Int.ofNat_lt.mpr s.ha)
    simpa only [mul_assoc] using u

theorem optimum {T : ℕ} (B : Board I T) (P F : I → Bool)
    (sz : ∀ i, s.size (B.d i)) (a : B.best s P) (h : B.okay (B.allOf F)) :
    Spectrum s (bill s B.d (diff P F)) :=
  ⟨_,_,law _ _ _ sz (B.conflict_of_best s P F sz a h)⟩

theorem exampleFees : ¬ Spectrum ⟨1,2,3,2,by decide,by decide,by decide,by decide⟩ 1 := by
  rintro ⟨u,v,⟨h,a,_⟩⟩
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul,mul_one] at h a
  omega
end Twin.Gap
