import Twin.AmountArithmetic

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
open Classical

theorem fullFee (l : Gap.unitFee s∣d) (h : s.ca*s.cb≤d) : sumFee s d := by
  obtain ⟨r,e,t⟩ := residue l
  have u : s.cb*r≤d := (Nat.mul_le_mul_left s.cb e.le).trans ((mul_comm ..).le.trans h)
  obtain ⟨n,w⟩ := (Nat.modEq_iff_dvd' u).mp t
  exact ⟨n,r,by omega⟩

def lane (s : Spec) (Z : ℕ) := (range Z).filter fun z => Gap.unitFee s∣z
def middle (s : Spec) (Z : ℕ) := (lane s Z).filter (sumFee s)
def failures (s : Spec) (P : ℕ → Prop) := (lane s (s.ca*s.cb)).filter (fun z => ¬P z)
def genus (s : Spec) :=
  (failures s (sumFee s)).card + (failures s (allowed s)).card

theorem lane_card (e : Gap.unitFee s∣Z) : (lane s Z).card=Z/Gap.unitFee s := by
  let d := Gap.unitFee s
  have h : 0<d := Nat.gcd_pos_of_pos_left _ s.hca
  have f : d*(Z/d)=Z := Nat.mul_div_cancel' e
  apply Eq.trans _ (card_range (Z/d))
  symm
  apply card_bij (fun i _ => d*i)
  · intro i g
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp g) h).trans_eq f),
      dvd_mul_right ..⟩
  · intro i _ j _ g
    exact (mul_right_inj' h.ne').mp g
  intro v g
  obtain ⟨l,u⟩ := mem_filter.mp g
  obtain ⟨i,a⟩ := u
  refine ⟨i,mem_range.mpr ?_,a.symm⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  rw [f]
  exact a.symm.trans_lt (mem_range.mp l)

theorem ends (h : s.ca*s.cb≤Z) :
    (lane s Z).filter (fun z => ¬sumFee s z) = failures s (sumFee s) := by
  ext z
  simp only [lane,failures,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,m⟩,b⟩
    exact ⟨⟨lt_of_not_ge (fun e => b (fullFee m e)),m⟩,b⟩
  rintro ⟨⟨a,m⟩,b⟩
  exact ⟨⟨a.trans_le h,m⟩,b⟩

theorem interior (s : Spec) (Z : ℕ) :
    (middle s Z).filter (fun z => allowed s (Z-z)) = below s Z := by
  ext z
  simp only [below,middle,lane,mem_filter,mem_range]
  exact ⟨fun ⟨⟨⟨a,_⟩,b⟩,c⟩ => ⟨a,b,c⟩,
    fun ⟨a,b,c⟩ => ⟨⟨⟨a,feeMultiple b⟩,b⟩,c⟩⟩

end
end Twin.Amount

