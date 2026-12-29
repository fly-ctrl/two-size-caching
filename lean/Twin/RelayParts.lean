import Twin.RelayWash

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {s : Spec} {t : D → ℕ}
    {e : ∀ x,Triple (n x)}

theorem one (s : Spec) (σ z : Bool) (j : Fin 3) (a : Easy R n)
    (b : ∀ j, Easy R (fun x => (e x j).val)) (k : Easy R t) :
    Roll R (fun x => sheet (Mist.one s σ z (e x) j) (t x)) := by
  have y : Easy R (fun x => t x+(wash s (Cols (n x)) z (s.h-1)).duration) :=
    (k.add (num _ ((s.h-1+1)*(s.x+s.y)))).congr fun _ => by rw [(shape_wash ..).2]
  have m := mix s ((num _ 2).mul a) (marks a (e:=e) b j σ) (reserves s j a) (steady s a) y
  exact (washed s z a k (s.h-1)).join (m.join (large s a (y.add (num _ (s.x+s.y)))))

theorem three (s : Spec) (σ : Bool) (a : Easy R n)
    (b : ∀ j, Easy R (fun x => (e x j).val)) (k : Easy R t) :
    Roll R (fun x => sheet (Mist.three s σ (e x)) (t x)) := by
  have y : Easy R (fun x => t x+(Capsule.test s σ true (e x) 0).duration) :=
    (k.add (num _ (days s))).congr fun _ => by rw [(shape_test ..).2]
  have m : Easy R (fun x => t x+(Capsule.test s σ true (e x) 0).duration+
      (Capsule.test s σ false (e x) 1).duration) :=
    (y.add (num _ (days s))).congr fun _ => by rw [(shape_test s σ false _ 1).2]
  exact (one (e:=e) s σ true 0 a b k).join
    ((one (e:=e) s σ false 1 a b y).join (one (e:=e) s σ false 2 a b m))

theorem three_shape {v} (s : Spec) (σ : Bool) (i : Triple v) :
    (clause s σ i).Shape (3*per s v) (3*days s) := by
  have h := (shape_test s σ true i 0).seq
    ((shape_test s σ false i 1).seq (shape_test s σ false i 2))
  convert h using 1 <;> first | rfl | ring

theorem number (s : Spec) (a : Easy R n) : Easy R (fun x => 3*per s (n x)) :=
  (num _ 3).mul ((((num _ 2).mul (columns a)).mul (num _ _)).sub (num _ 1))

end
end Twin.Relay

