import Twin.PledgeOwned

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

variable {e : ∀ x,Triple (n x)} {r : D → Fin 3}

theorem gate_print (s : Spec) (σ : Bool) (j : Fin 3) (a : Easy R n)
    (b : ∀ j, Easy R (fun x => (e x j).val)) (z : Easy R (fun x => (r x).val))
    (k : Easy R t) :
    Entries R (fun x => gate s σ (initial (n x)) (r x) (e x) j) t := by
  have i : Easy R (fun x => (side (e x j) σ).val) :=
    ((num _ 2).mul (b j)).add (num _ (if σ then 1 else 0))
  have v : Easy R (fun x => (tag (n x) j).val) :=
    ((num _ 2).mul a).add (num _ j.val)
  have f : Fast R (fun x => decide (initial (n x) (e x j)=σ)=true) :=
    (literal (b j) σ).congr fun _ => decide_eq_true_iff.symm
  have g : Fast R (fun x => decide (j=r x)=true) :=
    ((num _ j.val).eq z).congr fun _ => by rw [decide_eq_true_eq,Fin.ext_iff]
  exact combine s (columns a) (marks a (e:=e) b j σ) (use s i v f g) (middle s a z)
    (holder i v f) k

theorem first_print (s : Spec) (σ z : Bool) (j : Fin 3) (a : Easy R n)
    (b : ∀ j, Easy R (fun x => (e x j).val)) (f : Easy R (fun x => (r x).val))
    (k : Easy R t) :
    Entries R (fun x => one s σ z (initial (n x)) (r x) (e x) j) t := by
  have y : Easy R (fun x => t x+(wash s (Cols (n x)) z (s.h-1)).duration) :=
    (k.add (num _ ((s.h-1+1)*(s.x+s.y)))).congr fun _ => by rw [(shape_wash ..).2]
  have l := middle s a f
  have m := gate_print (e:=e) s σ j a b f y
  exact (washed s z (columns a) l k (s.h-1)).next
    (m.next (basic s false false (columns a) l (y.add (num _ (s.x+s.y)))))

theorem three_print (s : Spec) (σ : Bool) (a : Easy R n)
    (b : ∀ j, Easy R (fun x => (e x j).val)) (k : Easy R t) :
    Entries R (fun x => check s σ (initial (n x)) (e x)) t := by
  have y : Easy R (fun x => t x+(Capsule.test s σ true (e x) 0).duration) :=
    (k.add (num _ (days s))).congr fun _ => by rw [(shape_test ..).2]
  have m : Easy R (fun x => t x+(Capsule.test s σ true (e x) 0).duration+
      (Capsule.test s σ false (e x) 1).duration) :=
    (y.add (num _ (days s))).congr fun _ => by rw [(shape_test s σ false _ 1).2]
  have f := position (e:=e) σ b
  exact (first_print (e:=e) s σ true 0 a b f k).next
    ((first_print (e:=e) s σ false 1 a b f y).next (first_print (e:=e) s σ false 2 a b f m))

end
end Twin.Pledge

