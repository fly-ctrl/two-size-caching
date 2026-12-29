import Twin.PledgeDefault

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

variable {e : ∀ x,Triple (n x)} {r : D → Fin 3}

variable {i j : ∀ x,Fin (n x)} {u v : D → Bool}

theorem holder (a : Easy R (fun x => (i x).val)) (b : Easy R (fun x => (j x).val))
    (c : Fast R (fun x => u x=true)) :
    Easy R (fun x => (owner (i x) (j x) (u x)).val) :=
  (c.ite b a).congr fun _ => by unfold owner;split <;> rfl

theorem use (s : Spec) (a : Easy R (fun x => (i x).val)) (b : Easy R (fun x => (j x).val))
    (c : Fast R (fun x => u x=true)) (d : Fast R (fun x => v x=true)) :
    Values R (fun x => charge s (i x) (j x) (u x) (v x)) := by
  intro T V p h k e
  have l : Fast V (fun x => k x=i (p x)) := (e.eq (h a)).congr fun x => Fin.ext_iff.symm
  have r : Fast V (fun x => k x=j (p x)) := (e.eq (h b)).congr fun x => Fin.ext_iff.symm
  have q := num V s.a
  have z := num V 0
  apply ((c.pull h).ite (r.ite q z)
    ((d.pull h).ite ((l.or r).ite q z) (l.ite q z))).congr
  intro x
  dsimp only
  cases u (p x) <;> cases v (p x) <;> rfl

end
end Twin.Pledge
