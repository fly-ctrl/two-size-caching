import Twin.PledgeGate

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {v : ℕ} {x : Bits v} {p j : Fin 3}
    {z σ : Bool} {e : Triple v} {V : Panel v} {k : ℕ}

def focus (σ : Bool) (x : Bits v) (e : Triple v) : Fin 3 :=
  if x (e 0)=σ then 0 else if x (e 1)=σ then 1 else if x (e 2)=σ then 2 else 0

theorem focus_iff (σ : Bool) (x : Bits v) (e : Triple v) :
    x (e (focus σ x e))=σ ↔ hit σ x e := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨j,h⟩
  unfold focus
  split
  · assumption
  split
  · assumption
  split
  · assumption
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> contradiction

def span (s : Spec) (σ : Bool) (x : Bits v) (p : Fin 3) (e : Triple v) :
    Plan (clause s σ e) :=
  seq (one s σ true x p e 0) (seq (one s σ false x p e 1) (one s σ false x p e 2))

def check (s : Spec) (σ : Bool) (x : Bits v) (e : Triple v) :=
  span s σ x (focus σ x e) e

theorem amount (σ : Bool) (x : Bits v) (p : Fin 3) (e : Triple v) :
    debit σ x e p 0+(debit σ x e p 1+debit σ x e p 2)=if x (e p)=σ then 0 else 1 := by
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;>
    simp [debit,show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
      show (1:Fin 3)≠2 by decide,show (0:Fin 3)≠2 by decide]

theorem check_good (a : ∀ i,Capsule.advance true V (grid s x i)) (σ : Bool) (e : Triple v) :
    Good (check s σ x e) (capacity s v) V (grid s x (focus σ x e)) (penalty σ x e) := by
  let p := focus σ x e
  have u := Capsule.advance.refl (grid s x p)
  have g := (one_good (a p) σ e 0).join ((one_good u σ e 1).join (one_good u σ e 2))
  rw [amount] at g
  rw [penalty,← if_congr (focus_iff σ x e) (rfl : (0:ℕ)=0) (rfl : (1:ℕ)=1)]
  exact g

end
end Twin.Pledge
