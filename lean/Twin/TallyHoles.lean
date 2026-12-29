import Twin.TallyBill

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

open Classical

def missing (s : Spec) :=
  (failures s (sumFee s)).card+(failures s (Blow s)).card

theorem including (l : Gap.unitFee s∣W) :
    (lane s (W+1)).card=W/Gap.unitFee s+1 := by
  have u : W∉lane s W := by simp [lane]
  have h : lane s (W+1)=insert W (lane s W) := by
    ext z
    simp only [lane,mem_filter,mem_range,mem_insert]
    constructor
    · rintro ⟨g,f⟩
      exact (eq_or_lt_of_le (Nat.le_of_lt_succ g)).imp id (fun i => ⟨i,f⟩)
    rintro (rfl|⟨g,v⟩)
    · exact ⟨by omega,l⟩
    exact ⟨by omega,v⟩
  rw [h,card_insert_of_notMem u,lane_card l]

theorem opposite (e : Gap.unitFee s∣W) (h : 2*(s.ca*s.cb)≤W) :
    ((middle s (W+1)).filter (fun z => ¬Blow s (W-z))).card =
      (failures s (Blow s)).card := by
  apply card_bij (fun z _ => W-z)
  · intro z g
    obtain ⟨a,b⟩ := mem_filter.mp g
    have u := Nat.dvd_sub e (mem_filter.mp (mem_filter.mp a).1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge
      (fun l => b (Blow.conductor u l))),u⟩,b⟩
  · intro i a j b g
    simp only [middle,lane,mem_filter,mem_range] at a b
    omega
  intro z g
  simp only [failures,lane,mem_filter,mem_range] at g
  have u := Nat.dvd_sub e g.1.2
  have l : W-(W-z)=z := by omega
  refine ⟨W-z,?_,l⟩
  simp only [middle,lane,mem_filter,mem_range,l]
  exact ⟨⟨⟨by omega,u⟩,fullFee u (by omega)⟩,g.2⟩

theorem compatible (s : Spec) (W) :
    (middle s (W+1)).filter (fun z => Blow s (W-z))=Amount.counted (priceSet s W) W := by
  apply Finset.ext
  intro z
  rw [Amount.counted,mem_filter,mem_filter]
  simp only [middle,lane,priceSet,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨fun ⟨⟨⟨a,_⟩,b⟩,c⟩ => ⟨a,a,b,c⟩,
    fun ⟨_,a,b,c⟩ => ⟨⟨⟨a,feeMultiple b⟩,b⟩,c⟩⟩

theorem size (e : Gap.unitFee s∣W) (h : 2*(s.ca*s.cb)≤W) :
    (Amount.counted (priceSet s W) W).card+missing s=W/Gap.unitFee s+1 := by
  have a := card_filter_add_card_filter_not (s:=lane s (W+1)) (sumFee s)
  have b := card_filter_add_card_filter_not (s:=middle s (W+1)) (fun z => Blow s (W-z))
  rw [ends (by omega : s.ca*s.cb≤W+1),including e] at a
  rw [compatible,opposite e h] at b
  unfold middle at b
  unfold missing
  omega

end
end Twin.Tally
