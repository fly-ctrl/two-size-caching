import Twin.AmountEnd

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {H z : ℕ}
abbrev extend (L : Line I) (s : Spec) (X Y : ℕ) := seq L (finish s X Y)

namespace SourcePlan
variable (a : SourcePlan P s L C H x)

include a

theorem cert (X Y) : Cert (extend L s X Y) s C (total s H X Y)
    (Sum.elim x (Sum.elim (fullAmounts s.a X) (fullAmounts s.b Y))) :=
  (show Cert L s C H x from ⟨a.actual.proper,a.actual.opt,a.actual.forced.1.1⟩).combine
    (finish_cert s X Y a.space)

theorem allFees (X Y) : sumFee s (total s H X Y) :=
  add_sum a.fees ⟨X,Y,rfl⟩

theorem top (X Y) (p : P) :
    holds (extend L s X Y) s C (total s H X Y) := by
  have t := (from_plan (a.actual.success p)).2
  rw [Nat.sub_zero] at t
  exact seq_place a.actual.proper (finish_cert s X Y a.space).word t (finish_whole a.space)

theorem low (b : Tail s H X Y) (q : sumFee s z) (l : z≤s.ca*X) :
    holds (extend L s X Y) s C z := by
  have f := seq_place a.actual.proper (finish_cert s X Y a.space).word
    (bypass a.actual.proper a.space) (tail_small a.space b.1 q l)
  rwa [zero_add] at f

theorem high (d : ℕ) (h : allowed s d) (e : 0<d) (k : d≤s.ca*X) (Y : ℕ) :
    holds (extend L s X Y) s C (total s H X Y-d) := by
  obtain ⟨r,g,m,c⟩ := reduction h e
  obtain ⟨t,u⟩ := from_plan (a.offers _ g)
  have j : m≤X := Nat.le_of_mul_le_mul_left (by omega) s.hca
  have l := choose_tail (Y:=Y) a.space (Nat.sub_le X m) le_rfl
  have b := seq_place a.actual.proper (finish_cert s X Y a.space).word u l
  have w : H-r+amount s (X-m) Y=total s H X Y-d := by
    rw [amount,total,Nat.mul_sub]
    omega
  rwa [w] at b

theorem place (b : Tail s H X Y) (h : rule s P (total s H X Y) z) :
    holds (extend L s X Y) s C z := by
  obtain ⟨⟨e,g,w⟩,j⟩ := h
  by_cases q : z=total s H X Y
  · exact q ▸ a.top X Y (j q)
  by_cases k : z≤s.ca*X
  · exact a.low b g k
  have c : total s H X Y-z≤s.ca*X := by
    have := b.2
    unfold total
    omega
  have m := a.high _ w (by omega) c Y
  rwa [Nat.sub_sub_self e] at m

end SourcePlan

end
end Twin.Amount

