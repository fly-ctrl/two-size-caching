import Twin.PledgeDebit

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {v : ℕ} {x : Bits v} {p j : Fin 3}
    {z σ : Bool} {e : Triple v} {V : Panel v} {k : ℕ}

def gate (s : Spec) (σ : Bool) (x : Bits v) (p : Fin 3) (e : Triple v) (j : Fin 3) :=
  let i := side (e j) σ
  let r := tag v j
  let h := decide (x (e j)=σ)
  merge s {i,r} (grid s x p) (charge s i r h (decide (j=p))) (owner i r h)

def one (s : Spec) (σ z : Bool) (x : Bits v) (p : Fin 3) (e : Triple v) (j : Fin 3) :
    Plan (test s σ z e j) :=
  let U := grid s x p
  seq (clear s z U (s.h-1)) (seq (gate s σ x p e j) (layer s false false (wide _) U))

theorem gate_good (s : Spec) (σ : Bool) (x : Bits v) (p : Fin 3) (e : Triple v) (j : Fin 3) :
    Good (gate s σ x p e j) (capacity s v) (grid s x p) (grid s x p) (debit σ x e p j) := by
  have l := s.L_pos
  have a := chosen s (grid s x p) (side (e j) σ) (tag v j) (side_lt _ _ _).ne
    (decide (x (e j)=σ)) (decide (j=p)) (by
      intro h
      rw [grid,weight_side,if_pos (of_decide_eq_true h),one_mul]
      omega) (by
      intro h
      rw [grid,weight_tag,if_neg (of_decide_eq_false h),one_mul]
      omega)
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at a
  exact merged a.1 (grid_ok _ _ _) a.2

theorem one_good (a : Capsule.advance z V (grid s x p)) (σ : Bool) (e : Triple v) (j : Fin 3) :
    Good (one s σ z x p e j) (capacity s v) V (grid s x p) (debit σ x e p j) := by
  have b := grid_ok s x p
  have g := (complete b a (s.h-1)).join ((gate_good s σ x p e j).join (spread b (.refl _) false))
  rw [zero_add] at g
  exact g

end
end Twin.Pledge
