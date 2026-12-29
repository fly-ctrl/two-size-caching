import Twin.AmountGenus

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
open Classical

def tune (s : Spec) (Q : ℕ) :=
  Gap.unitFee s * (2*(Q+s.cb*(2*s.ca))+genus s)

theorem tuned {Q} (h : X≤Q) (s : Spec) : large s X (tune s Q) := by
  have g : 0<Gap.unitFee s := Nat.gcd_pos_of_pos_left _ s.hca
  refine ⟨dvd_mul_right ..,?_⟩
  unfold tune
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ g)

theorem plenty {H} (a : large s H Z) : 2*(s.ca*s.cb)≤Z := by
  have n : s.cb*(2*s.ca)=2*(s.ca*s.cb) := by ring
  have := a.2
  omega

theorem mod_two {Q} (a : Z=tune s Q) :
    (below s Z).card%2=0 := by
  have h := tuned (le_refl Q) s
  have e := count_formula h.1 (plenty h)
  have f : 0<Gap.unitFee s := Nat.gcd_pos_of_pos_left _ s.hca
  rw [common_eq] at e
  have g : tune s Q/Gap.unitFee s = 2*(Q+s.cb*(2*s.ca))+genus s := Nat.mul_div_cancel_left _ f
  rw [g] at e
  rw [a]
  omega

theorem odd_of {m Q} (a : Z=tune s Q)
    (b : m=(below s Z).card+if P then 1 else 0) : m%2=1 ↔ P := by
  have := mod_two a
  by_cases k : P
  · rw [if_pos k] at b
    exact ⟨fun _ => k,fun _ => by omega⟩
  rw [if_neg k] at b
  exact ⟨fun h => (by omega : False).elim,fun t => (k t).elim⟩

theorem Exact.odd {Q} (a : Exact P s L C Z x) (u : Z=tune s Q) :
    ((counted (found L s C) Z).card%2=1 ↔ P) ∧
    ((counted (stable L s C) Z).card%2=1 ↔ P) ∧
    ∀ b, ((counted (hitBill a.optimal.word.input s b C) (2*L.allFees s)).card%2=1 ↔ P) ∧
         ((counted (stayBill a.optimal.word.input s b C) (2*L.allFees s)).card%2=1 ↔ P) :=
  ⟨odd_of u a.count_path,odd_of u a.count_stable,fun b =>
    ⟨odd_of u (a.counts b).1,odd_of u (a.counts b).2⟩⟩

end
end Twin.Amount

