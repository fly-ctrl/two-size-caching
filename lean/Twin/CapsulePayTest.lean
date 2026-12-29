import Twin.CapsuleSound

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {x : Bits v} {p j : Fin 3}
  {z σ : Bool} {e : Triple v} {V : Panel v} {k : ℕ}

def debit (σ : Bool) (x : Bits v) (e : Triple v) (p j : Fin 3) : ℕ :=
  if j=p ∧ x (e j)≠σ then 1 else 0

theorem test_plan (a : advance z V (grid s x p)) (σ : Bool) (e : Triple v) (j) :
    (test s σ z e j).Plan (capacity s v) V (grid s x p) (debit σ x e p j) := by
  have b := grid_ok s x p
  have l := wash_plan b a (s.h-1)
  have r := spread b (.refl _) false
  have m : (Mix.block s {side (e j) σ,tag v j}).Plan (capacity s v) (grid s x p)
      (grid s x p) (debit σ x e p j) := by
    unfold debit
    split
    · exact Mix.pay_two b (side_lt _ _ _).ne
    next h =>
      have := s.L_pos
      apply Mix.pay_one b
      by_cases e' : j=p
      · have g := not_not.mp (fun c => h ⟨e',c⟩)
        left
        rw [grid,weight_side,if_pos g,one_mul]
        omega
      right
      rw [grid,weight_tag,if_neg e',one_mul]
      omega
  have q := l.seq (m.seq r)
  rw [zero_add] at q
  exact q

theorem clause_plan (a : advance true V (grid s x p)) (σ : Bool) (e : Triple v) :
    (clause s σ e).Plan (capacity s v) V (grid s x p) (if x (e p)=σ then 0 else 1) := by
  have m := (test_plan a σ e 0).seq ((test_plan (.refl (grid s x p)) σ e 1).seq
    (test_plan (.refl (grid s x p)) σ e 2))
  have h : p=0 ∨ p=1 ∨ p=2 := by omega
  rcases h with rfl|rfl|rfl <;> simpa only [clause,debit,show (0:Fin 3)≠1 by decide,
    show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,↓reduceIte,
    true_and,false_and,Nat.zero_add,Nat.add_zero,ite_not] using m

end Twin.Capsule

