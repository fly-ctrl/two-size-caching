import Twin.AmountOutput

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {k : Kit s} {G : Capsule.CNF.Source v}

namespace Output
variable (k : Kit s) (G : Capsule.CNF.Source v)

def factor (k : Kit s) :=
  Kit.quadratic s k.T+tune s (Kit.quadratic s k.T*max s.ca s.cb)

theorem estimate :
    overhead k G+target k G≤factor k*(Capsule.CNF.mass G+k.n)^2 := by
  let r := (Capsule.CNF.mass G+k.n)^2
  let q := Kit.quadratic s k.T
  let d := max s.ca s.cb
  have l : 0<r := by unfold r Capsule.CNF.mass;positivity
  have t : tune s (q*r*d)≤tune s (q*d)*r := by
    unfold tune
    rw [mul_assoc (Gap.unitFee s)]
    apply Nat.mul_le_mul_left
    rw [add_mul, mul_assoc 2,add_mul,mul_right_comm q]
    have := Nat.le_mul_of_pos_right (genus s) l
    have := Nat.le_mul_of_pos_right (s.cb*(2*s.ca)) l
    omega
  exact (Nat.add_le_add_left t (q*r)).trans (add_mul ..).ge

variable {k G}

theorem displayed (a : universal k) (G : Capsule.CNF.Source v) :
    let Z := target k G
    Exact (∃ x,Capsule.CNF.sat G x) s (word k G Z) (k.cap G) Z
      (fun i => (vector k G Z i:ℝ)) := (prescribed a (tuned (limit k G) _)).1

theorem bounded (a : universal k) (G : Capsule.CNF.Source v) :
    let Z := target k G
    let b := factor k*(Capsule.CNF.mass G+k.n)^2
    Fintype.card (Id k G Z)≤b ∧ Z≤b ∧ (displayed a G).optimal.word.input.len≤2*b := by
  have h := estimate k G
  have r := (prescribed a (tuned (limit k G) _)).2.trans h
  exact ⟨r,(Nat.le_add_left ..).trans h,(Nat.mul_le_mul_right 2 r).trans (Nat.mul_comm ..).le⟩

theorem odd (a : universal k) (G : Capsule.CNF.Source v) :
    let Z := target k G
    let L := word k G Z
    let w := (displayed a G).optimal.word
    let P := ∃ x,Capsule.CNF.sat G x
    let C := k.cap G
    ((counted (found L s C) Z).card%2=1 ↔ P) ∧
    ((counted (stable L s C) Z).card%2=1 ↔ P) ∧
    ∀ b, ((counted (hitBill w.input s b C) (2*L.allFees s)).card%2=1 ↔ P) ∧
         ((counted (stayBill w.input s b C) (2*L.allFees s)).card%2=1 ↔ P) :=
  (displayed a G).odd (Q:=ceiling k G) rfl
end Output

end
end Twin.Amount

