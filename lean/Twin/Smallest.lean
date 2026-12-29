import Twin.TestCoin

namespace Twin.Gap

def span (s : Spec) := (s.a/gapUnit s)*(s.b/gapUnit s)
def works (s : Spec) (i : ℕ) := accepts s ((i+1:ℕ)*unitFee s:ℕ)
def smallest (s : Spec) :=
  (((List.range (span s)).find? (works s)).getD 0 + 1) * unitFee s

theorem smallest_eq (s : Spec) : smallest s = least s := by
  obtain ⟨t,ht,le,f⟩ := search_bound s
  have e : t-1+1 = t := by omega
  have check (i : ℕ) : works s i = true ↔ Spectrum s (↑((i+1)*unitFee s:ℕ)) :=
    accepts_spec s _
  have found : (List.range (span s)).find? (works s) = some (t-1) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_,t-1,by rw [List.length_range]; unfold span; omega,List.getElem_range _,?_⟩
    · rw [check,e,← f]
      exact (minimum s).2
    · intro j h
      rw [List.getElem_range,Bool.not_eq_true',← Bool.not_eq_true]
      intro g
      have u : 0 < unitFee s := Nat.gcd_pos_of_pos_left s.cb s.hca
      have q := minimal (Nat.mul_pos (Nat.succ_pos _) u) ((check j).mp g)
      rw [f,mul_le_mul_iff_left₀ u] at q
      omega
  unfold smallest
  rw [found,Option.getD_some,e,← f]

def demo : Spec := ⟨2,3,4,5,by decide,by decide,by decide,by decide⟩

theorem demo_gap : least demo = 2 := by
  have e : Spectrum demo 2 := by
    refine ⟨3,-2,?_,?_,?_⟩ <;> decide
  have a := minimal (by decide : 0 < 2) (s:=demo) e
  obtain ⟨h,u,v,c⟩ := minimum demo
  have i := c.cost
  have j := c.large
  change (least demo:ℤ) = 4*u+5*v at i
  change 5*((3*v)%2) ≤ 3*(least demo:ℤ) at j
  omega

end Twin.Gap
