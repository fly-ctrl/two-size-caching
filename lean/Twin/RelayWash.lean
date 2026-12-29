import Twin.RelayProfiles

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {s : Spec} {t : D → ℕ}

def sheet {k C : ℕ} {A : Block s (k+3)} {B F : Row (k+3)} {r : Mist.Rule}
    (a : Mist.Ink A C B F r) (t : ℕ) : Sheet :=
  ⟨A.out t,a.fill t⟩

theorem small (s : Spec) (z : Bool) (a : Easy R n) (k : Easy R t) :
    Roll R (fun x => sheet ((Mist.profile s (n x)).little z) (t x)) :=
  fill (s:=s) (c:=true) (z:=z) (W:=fun x => wide (Cols (n x))) (columns a)
    (fun {_ _ _} _ _ _ => num _ 2) (steady s a) k

theorem large (s : Spec) (a : Easy R n) (k : Easy R t) :
    Roll R (fun x => sheet (Mist.profile s (n x)).large (t x)) :=
  fill (s:=s) (c:=false) (z:=false) (W:=fun x => wide (Cols (n x))) (columns a)
    (fun {_ _ _} _ _ _ => num _ 2) (steady s a) k

theorem anchor (s : Spec) (w : Bool) (j : Fin 3) (a : Easy R n) (k : Easy R t) :
    Roll R (fun x => sheet (Mist.anchor s (n x) (fun _ => w) j) (t x)) :=
  fill (s:=s) (c:=false) (z:=false) (columns a) (band a w j) (occupied s a w j) k

theorem flush (s : Spec) (z : Bool) (a : Easy R n) (k : Easy R t) :
    Roll R (fun x => sheet ((Mist.profile s (n x)).flushed z) (t x)) :=
  (small s z a k).join (large s a (k.add (num _ (s.time (each s true)))))

theorem washed (s : Spec) (z : Bool) (a : Easy R n) (k : Easy R t) (d : ℕ) :
    Roll R (fun x => sheet ((Mist.profile s (n x)).washed z d) (t x)) := by
  induction d with
  | zero => exact flush s z a k
  | succ d ih =>
    have y : Easy R (fun x => t x+(wash s (Cols (n x)) z d).duration) :=
      (k.add (num _ ((d+1)*(s.x+s.y)))).congr fun _ => by rw [(shape_wash ..).2]
    exact ih.join (flush s false a y)

theorem tail (s : Spec) (a : Easy R n) (k : Easy R t) :
    Roll R (fun x => sheet (Mist.terminal s (n x)) (t x)) :=
  (small s false a k).join (anchor s false 2 a (k.add (num _ (s.time (each s true)))))

end
end Twin.Relay
