import Twin.MistPin

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {n : ℕ} (B : Bundle n) (f : Vector B.net)
theorem grouped (P : Job → Prop) [DecidablePred P] :
    (∑ i, if P (B.net.job i) then f i else 0)=
      ∑ v, if P (B.task v) then col B f v else 0 := by
  change (∑ i : Copy.Ix B, if P (B.task i.1) then f i else 0)=_
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases g : P (B.task i) <;> simp [g,col]

theorem starts (t r) : incoming B.net f t r=
    ∑ i, if (B.task i).l=t ∧ (B.task i).i≤r then col B f i else 0 :=
  grouped B f (fun j => j.l=t ∧ j.i≤r)

theorem stops (t r) : outgoing B.net f t r=
    ∑ i, if (B.task i).r=t ∧ (B.task i).j≤r then col B f i else 0 :=
  grouped B f (fun j => j.r=t ∧ j.j≤r)

theorem level (t) : B.net.across f t=
    ∑ i, if (B.task i).l≤t ∧ t<(B.task i).r then col B f i else 0 :=
  grouped B f (fun j => j.l≤t ∧ t<j.r)

variable {B} {V : Row n}
theorem Within.starts (h : Within B V) (t r) :
    incoming B.net (allot B V) t r=
      (↑(∑ i, if (B.task i).l=t ∧ (B.task i).i≤r then V i else 0):ℝ) := by
  rw [Mist.starts]
  simp [h.col]

theorem Within.stops (h : Within B V) (t r) :
    outgoing B.net (allot B V) t r=
      (↑(∑ i, if (B.task i).r=t ∧ (B.task i).j≤r then V i else 0):ℝ) := by
  rw [Mist.stops]
  simp [h.col]

theorem Within.level (h : Within B V) (t) :
    B.net.across (allot B V) t=
      (↑(∑ i, if (B.task i).l≤t ∧ t<(B.task i).r then V i else 0):ℝ) := by
  rw [Mist.level]
  simp [h.col]

end
end Twin.Mist

