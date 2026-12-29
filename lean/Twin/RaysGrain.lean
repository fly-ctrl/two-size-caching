import Twin.RaysUnder

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Capsule.Mix Turn
variable {M : Finset (Fin n)} {t : ℕ} {p : (net s M t).Pick}

theorem mix (ne : s.x≠s.y) (g : s.L∣C) (M : Finset (Fin n)) :
    Records (Mix.block s M) C C := by
  rintro _ _ _ _ D ⟨t,p,h,_⟩ _
  have q : Charge s (net s M t) p C t (Mix.finish s t) D := by
    unfold Mix.finish; rw [add_assoc]; exact h
  exact ⟨_,_,Nat.sub_le _ _,(report ne g q).1⟩

theorem loose {V U : Row n} (ne : s.x≠s.y) (g : s.L∣C)
    (z' : Walk (Mix.block s M) C V U 0 d D) (v : Safe s D C) :
    (D=0 ∨ base s ≤ D) ∧ ∀ r T,s.a∣T → pre V r≤T → pre U r+d<T+s.L := by
  obtain ⟨t,p,h,l,b,f⟩ := z'
  have q : Charge s (net s M t) p C t (Mix.finish s t) D := by
    unfold Mix.finish;rw [add_assoc];exact h
  have m : d=C-Turn.tail s M t p := by
    unfold Turn.tail Mix.finish;rw [add_assoc];exact f
  let E := C-head s M t p+d
  have a : D=cost s E (C-center s M t p) := by
    unfold E
    rw [m]
    exact (report ne g q).1
  have k := v.bound _ _ (Nat.sub_le _ _) a
  have x := v.short
  rw [a] at x
  have w := x.limit
  constructor
  · by_cases t' : E=0
    · have o : C-center s M t p<s.L := by unfold within at k;split at k <;> omega
      have b' := (report ne g q).2 (show C-head s M t p + (C-Turn.tail s M t p)=0
        by rw [← m];exact t')
      left
      rw [a,t',Nat.eq_zero_of_dvd_of_lt b' o]
      simp [cost]
    right
    rw [a,cost]
    exact le_add_right (Nat.le_mul_of_pos_right _ (by omega))
  intro r T j u
  have i : (net s M t).starts p t r≤pre V r+0 := l r
  rw [starts_in s M t p r,add_zero] at i
  have o : (net s M t).stops p (Mix.finish s t) r=pre U r := by
    unfold Mix.finish;rw [add_assoc];exact b r
  rw [stops_out s M t p r] at o
  obtain ⟨t',p'⟩ := carry ne q r
  rw [← o]
  exact prefixGap (multiple ne r) j (Nat.dvd_lcm_left _ _) w t' p'
    (shorter ne g k) ((Nat.le_add_right _ _).trans (i.trans u))

end Border

end

end Twin.Rays
