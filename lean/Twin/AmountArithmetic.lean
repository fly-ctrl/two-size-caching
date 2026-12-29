import Twin.AmountPrices

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

theorem is_coin (s : Spec) (z : ℕ) :
    Gap.Coin s.ca s.cb z ↔ sumFee s z := by
  constructor
  · rintro ⟨u,v,g,h,t⟩
    refine ⟨u.toNat,v.toNat,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg g,Int.toNat_of_nonneg h,t]
  rintro ⟨u,v,rfl⟩
  exact ⟨u,v,Nat.cast_nonneg _,Nat.cast_nonneg _,by simp⟩

def test (s : Spec) (Z z : ℕ) :=
  Gap.testCoin s.ca s.cb z && Gap.accepts s ((Z-z:ℕ):ℤ)

def common (s : Spec) (Z : ℕ) := ((range Z).filter fun z => test s Z z=true).card

theorem common_eq (s : Spec) (Z : ℕ) : common s Z = (below s Z).card := by
  classical
  unfold common below
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [test,Bool.and_eq_true,Gap.testCoin_spec _ s.hca s.hcb,is_coin,
    Gap.accepts_spec,allowed]

theorem fill_small (v : s.ca∣s.cb) :
    sumFee s i ↔ s.ca∣i := by
  constructor
  · rintro ⟨m,n,rfl⟩
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left v _)
  rintro ⟨m,rfl⟩
  exact ⟨m,0,by simp⟩

theorem consecutive_values (a : s.ca∣s.cb) (e : sumFee s Z) :
    admissible s Z i ↔ i≤Z ∧ s.ca∣i := by
  refine ⟨fun g => ⟨g.1,(fill_small a).mp g.2.1⟩,?_⟩
  rintro ⟨f,h⟩
  exact ⟨f,(fill_small a).mpr h,allowed.of_fee ((fill_small a).mpr
    (Nat.dvd_sub ((fill_small a).mp e) h))⟩

theorem single (a : s.ca=1) (e : sumFee s Z) :
    admissible s Z i ↔ i≤Z := by
  rw [consecutive_values (show s.ca∣s.cb by rw [a];exact one_dvd _) e,a]
  simp

end
end Twin.Amount
