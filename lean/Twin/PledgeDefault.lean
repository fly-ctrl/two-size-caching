import Twin.PledgeCases

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

variable {e : ∀ x,Triple (n x)} {r : D → Fin 3}

def initial (v : ℕ) : Capsule.Bits v := fun i => decide (true=decide (i.val%2=0))

theorem literal {i : ∀ x,Fin (n x)} (b : Easy R (fun x => (i x).val)) (σ : Bool) :
    Fast R (fun x => initial (n x) (i x)=σ) :=
  (((b.mod (num _ 2)).zero).iff (Poly.test R (σ=true))).congr fun _ => by
    cases σ <;> simp [initial]

theorem position (σ : Bool) (b : ∀ j,Easy R (fun x => (e x j).val)) :
    Easy R (fun x => (focus σ (initial (n x)) (e x)).val) := by
  have h (j) := literal (b j) σ
  apply ((h 0).ite (num _ 0) ((h 1).ite (num _ 1)
    ((h 2).ite (num _ 2) (num _ 0)))).congr
  intro x
  unfold focus
  split_ifs <;> rfl

theorem middle (s : Spec) (a : Easy R n) (z : Easy R (fun x => (r x).val)) :
    Values R (fun x => Capsule.grid s (initial (n x)) (r x)) := by
  intro T V q h i e
  have y := e.div (num _ 2)
  have l := ((y.mod (num _ 2)).zero).iff ((e.mod (num _ 2)).zero)
  have f := (e.eq (((num _ 2).mul (h a)).add (h z))).ite (num _ 2) (num _ 1)
  apply (((y.lt (h a)).ite (l.ite (num _ 2) (num _ 1)) f).mul (num _ s.L)).congr
  intro x
  unfold Capsule.grid weight
  by_cases b : (i x).val/2<n (q x) <;> simp [b,initial]

end
end Twin.Pledge

