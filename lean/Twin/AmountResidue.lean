import Twin.AmountMonoid

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}

theorem residue (g : Gap.unitFee s∣d) :
    ∃ v : ℕ,v<s.ca ∧ s.cb*v ≡ d [MOD s.ca] := by
  obtain ⟨t,e⟩ := g
  have a : 0<(s.ca:ℤ) := Nat.cast_pos.mpr s.hca
  let u := Nat.gcdA s.ca s.cb*(t:ℤ)
  let w := Nat.gcdB s.ca s.cb*(t:ℤ)
  have f : (d:ℤ)=s.ca*u+s.cb*w := by
    rw [e,Nat.cast_mul,Gap.unitFee,Nat.gcd_eq_gcd_ab]
    unfold u w
    ring
  have k := Int.emod_nonneg w a.ne'
  have r := Int.emod_lt_of_pos w a
  refine ⟨(w%s.ca).toNat,by omega,Nat.modEq_iff_dvd.mpr ?_⟩
  rw [Nat.cast_mul,Int.toNat_of_nonneg k,f]
  refine ⟨u+(s.cb:ℤ)*(w/s.ca),?_⟩
  have := congrArg (fun m => (s.cb:ℤ)*m) (Int.emod_add_mul_ediv w s.ca)
  linarith

theorem feeMultiple (a : sumFee s d) : Gap.unitFee s∣d :=
  Gap.multiple (allowed.of_fee a)

theorem smallSum (h : sumFee s d) (l : d≤s.ca*X) (g : s.ca≤Y) :
    ∃ u v,u≤X ∧ v≤Y ∧ d=s.ca*u+s.cb*v := by
  obtain ⟨u,v,e⟩ := h
  have k := Nat.mod_lt v s.hca
  have z : d=s.ca*(u+s.cb*(v/s.ca))+s.cb*(v%s.ca) := by
    have := congrArg (fun m => s.cb*m) (Nat.mod_add_div v s.ca)
    rw [e]
    linarith
  exact ⟨_,_,Nat.le_of_mul_le_mul_left (by omega) s.hca,k.le.trans g,z⟩

def list (s : Spec) := (range (s.ca*s.cb+1)).filter
  (fun r : ℕ => 0<r ∧ Gap.accepts s r=true)

theorem listed : d ∈ list s ↔ 0<d ∧ d≤s.ca*s.cb ∧ allowed s d := by
  rw [list,mem_filter,mem_range,Nat.lt_succ_iff,Gap.accepts_spec]
  unfold allowed
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

theorem first_list (s) : s.ca ∈ list s :=
  listed.mpr ⟨s.hca,Nat.le_mul_of_pos_right _ s.hcb,allowed.first s⟩

theorem least_list (s) : Gap.least s ∈ list s :=
  listed.mpr ⟨(Gap.minimum s).1,(Gap.bound s).trans ((min_le_left ..).trans
      (Nat.le_mul_of_pos_right _ s.hcb)),(Gap.minimum s).2⟩

theorem reduction (a : allowed s d) (b : 0<d) : ∃ r∈list s,∃ k,d=r+s.ca*k := by
  by_cases c : d≤s.ca*s.cb
  · exact ⟨_,listed.mpr ⟨b,c,a⟩,0,by simp⟩
  obtain ⟨v,k,f⟩ := residue (Gap.multiple a)
  suffices h : ∃ r∈list s,r ≡ d [MOD s.ca] by
    obtain ⟨r,l,z⟩ := h
    have m := (listed.mp l).2.1
    obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' (by omega : r≤d)).mp z
    exact ⟨r,l,n,by omega⟩
  by_cases g : 0<v
  · exact ⟨_,listed.mpr ⟨Nat.mul_pos s.hcb g,(Nat.mul_le_mul_left s.cb k.le).trans (Nat.mul_comm ..).le,
      (allowed.second s).times v⟩,f⟩
  rw [show v=0 by omega,mul_zero] at f
  exact ⟨_,first_list s,(show s.ca ≡ 0 [MOD s.ca] by simp [Nat.ModEq]).trans f⟩

end
end Twin.Amount
