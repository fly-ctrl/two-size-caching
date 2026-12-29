import Twin.AmountEdges

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
open Classical

theorem opposed (e : Gap.unitFee s∣Z) (h : 2*(s.ca*s.cb)≤Z) :
    ((middle s Z).filter (fun z => ¬allowed s (Z-z))).card =
      (failures s (allowed s)).card := by
  apply card_bij (fun z _ => Z-z)
  · intro z g
    obtain ⟨a,b⟩ := mem_filter.mp g
    have u := Nat.dvd_sub e (mem_filter.mp (mem_filter.mp a).1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge
      (fun l => b (allowed.of_fee (fullFee u l)))),u⟩,b⟩
  · intro i a j b g
    simp only [middle,lane,mem_filter,mem_range] at a b
    omega
  intro z g
  simp only [failures,lane,mem_filter,mem_range] at g
  have w : z≠0 := fun a => g.2 (a ▸ allowed.empty s)
  have u := Nat.dvd_sub e g.1.2
  have l : Z-(Z-z)=z := by omega
  refine ⟨Z-z,?_,l⟩
  simp only [middle,lane,mem_filter,mem_range,l]
  exact ⟨⟨⟨by omega,u⟩,fullFee u (by omega)⟩,g.2⟩

theorem count_formula (e : Gap.unitFee s∣Z) (h : 2*(s.ca*s.cb)≤Z) :
    common s Z+genus s=Z/Gap.unitFee s := by
  have a := card_filter_add_card_filter_not (s:=lane s Z) (sumFee s)
  have b := card_filter_add_card_filter_not (s:=middle s Z) (fun z => allowed s (Z-z))
  rw [ends (by omega : s.ca*s.cb≤Z),lane_card e] at a
  rw [interior,opposed e h] at b
  rw [common_eq,genus]
  unfold middle at b
  omega

theorem Exact.offset (a : Exact P s L C Z x) (h : 2*(s.ca*s.cb)≤Z) :
    (counted (found L s C) Z).card+genus s=Z/Gap.unitFee s+if P then 1 else 0 := by
  rw [a.count_path,← count_formula (feeMultiple a.fee) h,common_eq,add_right_comm]

end
end Twin.Amount

