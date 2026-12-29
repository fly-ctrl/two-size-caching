import Twin.WordBoard

/-! Consequences for actual paths and two-visit inventories. -/
namespace Twin.Line
noncomputable section
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} (a : L.Word s)
include a

theorem Word.gain (f : Bool) (C : ℕ) (x : I → ℝ) :
    (a.board f C).gain s x = (s.scale:ℝ) * L.profit s x := by
  rw [Board.gain,profit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change x i * (s.time (L.size i):ℝ) = _
  have d : (0:ℝ) < L.size i := Nat.cast_pos.mpr (s.pos (a.sizes i))
  have e := congrArg (Nat.cast : ℕ → ℝ) (s.unit_price (a.sizes i))
  simp only [Nat.cast_mul] at e
  rw [← mul_div_assoc,← mul_assoc,eq_div_iff d.ne',mul_right_comm, mul_comm (x i)
    (L.size i:ℝ)]
  linarith only [congrArg (fun q : ℝ => x i*q) e]

theorem Word.feasible {P : I → Bool} {f : Bool} {C : ℕ} :
    L.relax f C (L.units P) ↔ L.Possible f P C := by
  cases f
  · exact (L.binary P).trans (a.optional_iff P).symm
  · exact L.forced_binary P C

omit a in
theorem valued (L : Line I) (s : Spec) (P F : I → Bool) :
    Gap.bill s L.size (Gap.diff P F) = (L.value s P:ℤ) - L.value s F := by
  rw [Gap.bill,value,value,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases e : P i <;> cases f : F i <;> simp [Gap.diff,e,f]

theorem Word.spectrum {P F : I → Bool} {C : ℕ} {f : Bool}
    (hp : L.Possible f P C) (hf : L.Possible f F C)
    (best : ∀ z, L.relax f C z → L.profit s z ≤ L.value s P) :
    Gap.Spectrum s ((L.value s P:ℤ) - L.value s F) := by
  have good := a.feasible.mpr hp
  have room : f → ∀ i, L.size i ≤ C := by
    rintro rfl
    exact a.page_le C (L.units P) good
  have h : (a.board f C).best s P := by
    refine ⟨(a.support f _ room).mp good,?_⟩
    intro z g
    change _ ≤ (a.board f C).gain s (L.units P)
    rw [a.gain,a.gain,a.binary_profit]
    exact mul_le_mul_of_nonneg_left (best z ((a.support f _ room).mpr g)) (by positivity)
  rw [← valued]
  exact Gap.optimum s (a.board f C) P F a.sizes h
    ((a.support f (L.units F) room).mp (a.feasible.mpr hf))

theorem Word.path_spectrum {P F : I → Bool} {C : ℕ}
    (hp : L.Fits P C) (hf : L.Fits F C)
    (best : ∀ z, L.LP C z → L.profit s z ≤ L.value s P) :
    Gap.Spectrum s ((L.value s P:ℤ) - L.value s F) :=
  a.spectrum ((a.optional_iff _).mpr hp) ((a.optional_iff _).mpr hf) best

theorem Word.cost_spectrum {x y : Inventory I} {f : Bool} {C : ℕ}
    (hx : a.input.Run f C x) (hy : a.input.Run f C y)
    (best : ∀ z, L.relax f C z →
      L.profit s z + a.input.cost s x ≤ ((2 * L.allFees s:ℕ):ℝ)) :
    Gap.Spectrum s ((a.input.cost s y:ℤ) - a.input.cost s x) := by
  have h := a.bill hx
  have g := a.bill hy
  have e : (a.input.cost s y:ℤ) - a.input.cost s x =
      (L.value s (L.hits x):ℤ) - L.value s (L.hits y) := by omega
  rw [e]
  apply a.spectrum (a.project hx) (a.project hy)
  intro z hz
  specialize best z hz
  rw [← h,Nat.cast_add] at best
  linarith

end
end Twin.Line
