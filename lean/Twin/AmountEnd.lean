import Twin.AmountStubs

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

abbrev finish (s : Spec) (X Y : ℕ) := seq (stubs s.a X) (stubs s.b Y)
def amount (s : Spec) (X Y : ℕ) := s.ca*X+s.cb*Y

theorem finish_cert (s : Spec) (X Y) (b : s.b≤C) :
    Cert (finish s X Y) s C (amount s X Y)
      (Sum.elim (fullAmounts s.a X) (fullAmounts s.b Y)) := by
  have a := stub_cert (.inl rfl : s.size s.a) b X
  have c := stub_cert (.inr rfl : s.size s.b) b Y
  rw [s.fee_a] at a
  rw [s.fee_b] at c
  exact a.combine c

theorem choose_tail (b : s.b≤C) (a : u≤X) (c : v≤Y) :
    holds (finish s X Y) s C (amount s u v) := by
  have l := release (.inl rfl : s.size s.a) b a
  have r := release (.inr rfl : s.size s.b) b c
  rw [s.fee_a] at l
  rw [s.fee_b] at r
  exact seq_place (consecutive (.inl rfl) X) (consecutive (.inr rfl) Y) l r

theorem finish_whole (b : s.b≤C) : holds (finish s X Y) s C (amount s X Y) :=
  choose_tail b le_rfl le_rfl

theorem finish_loses (b : s.b≤C) (p : Fin X⊕Fin Y → Bool)
    (h : (finish s X Y).Fits p C) :
    (finish s X Y).value s p ≤ amount s X Y ∧
      allowed s (amount s X Y-(finish s X Y).value s p) := by
  have a := finish_cert s X Y b
  obtain ⟨q,_,f,e⟩ := finish_whole (X:=X) (Y:=Y) b
  exact less a.word q p (fit a.word f) h e a.upper.2.2

theorem tail_small (b : s.b≤C) (g : s.ca≤Y) (a : sumFee s d) (c : d≤s.ca*X) :
    holds (finish s X Y) s C d := by
  obtain ⟨l,r,q,u,e⟩ := smallSum a c g
  rw [e]
  exact choose_tail b q u

theorem from_plan (a : plan L s C Z d) :
    d≤Z ∧ holds L s C (Z-d) := by
  obtain ⟨p,x,f,e⟩ := a
  exact ⟨by omega,p,x,f,by omega⟩

end
end Twin.Amount

