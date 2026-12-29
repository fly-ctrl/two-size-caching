import Twin.SeamBoarding

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}
variable {A : Gap.Pair}

def Built (s : Spec) (C M : ℕ) :=
  ∃ (D : Net) (T : ℕ) (p q : D.Pick),
    Dock s (D.splitLine 3) C (row D T) p q ∧ D.count≤M

theorem constructed (a : Gap.Contrast s (Gap.least s) A T)
    (w : Widths s A.work.count U V W) (b : Tier s i j)
    (k : volume s W A.work.count+s.L=C) :
    let x := smallJobs s A T U
    let y := bigJobs s A T V
    let D := deck (scheme A.work s i j x y) s T
    Dock s (D.splitLine 3) C (row D T)
      (keep s T (selectAll A.red s i j x y)) (keep s T (selectAll A.blue s i j x y)) ∧
      D.count ≤ A.work.count+T*C+T*s.h := by
  let x := smallJobs s A T U
  let y := bigJobs s A T V
  let R := scheme A.work s i j x y
  let P := selectAll A.red s i j x y
  let Q := selectAll A.blue s i j x y
  let D := deck R s T
  let B := volume s W A.work.count
  have costs : R.gain s Q+Gap.least s=R.gain s P := scheme_gain a.charge.symm
  have r : Port s D T (B+s.L) (keep s T P) := by
    refine port (scheme_regular a.ok _) a.time ?_ (scheme_limit a.ok b.cost)
    intro z hz
    exact (scheme_level i j s A.red x y ⟨z,hz⟩).trans (ledger a.ok A.red w _)
  constructor
  · rw [← k]
    exact dock r (full_service a.ok (b.enough.trans w.low.2) w.align (boardRed a w b))
      (full_service a.ok w.low.2 w.align (boardBlue a w b)) (keep_gain costs)
  rw [deck_count]
  exact Nat.add_le_add_right ((scheme_count s x y i j (ledger a.ok A.red w)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left T (show B≤C by unfold B;omega)) _)) _

theorem vessel (s : Spec) :
    ∃ n T,∀ k : ℕ,4*n+5≤k → Built s (k*s.L) (n+T*(k*s.L)+T*s.h) := by
  obtain ⟨A,T,a⟩ := Gap.realize (Gap.minimum s).2 (Gap.minimum s).1
  obtain ⟨i,j,b⟩ := tiers s
  refine ⟨A.work.count,T,?_⟩
  intro k e
  obtain ⟨U,V,W,w,g⟩ := dimensions s A.work.count k e
  exact ⟨_,_,_,_,constructed a w b g⟩

end
end Twin.Seam
