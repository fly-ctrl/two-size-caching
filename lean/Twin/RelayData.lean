import Twin.RelayFields

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {v : ℕ} {G : ∀ x,Source (n x)} (s : Spec)

def pathFile (g : Source v) : File :=
  let a := circuit s (CNF.build g)
  Poly.sheet (a.out 0).N.num a.path (capacity s (2*mass g)) (target s (CNF.build g))

def cacheFile (g : Source v) : File :=
  let a := circuit s (CNF.build g)
  ⟨Wire.encode a.valid.input (a.out 0).N.num,capacity s (2*mass g),budget s (CNF.build g)⟩

def loadFile (g : Source v) :=
  column (sheet (Mist.chain s (CNF.build g)) 0) (fun _ _ _ z => z)

theorem readers (u : Easy R n) (t : Table R G) :
    Reader R (fun x => pathFile s (G x)) ∧ Reader R (fun x => cacheFile s (G x)) ∧
    Flat R (fun x => loadFile s (G x)) := by
  obtain ⟨b,k,l⟩ := t.levels u
  have a := direct s u t
  have w := (columns b).add (num _ 3)
  have c := ((num _ 3).mul b).add (num _ 4)
  have h := c.mul (num _ s.L)
  have z := c.mul ((num _ (2*s.h*s.cb+s.m*s.ca)).add
    (((num _ 3).mul (k.len.add l.len)).mul (num _ (Capsule.gain s))))
  have f := a.on (f:=fun _ _ j _ _ => s.fee j.d)
    (fun {_ _ _} _ {_ _ _ _} _ g _ _ => g.d.fee s)
  have y := a.raw (s:=s) w (fun x => (circuit s (CNF.build (G x))).valid)
  exact ⟨⟨a.path s w,h,z⟩,⟨y,h,((num _ 2).mul f).sub z⟩,
    a.fields (f:=fun _ _ _ _ z => z) (fun {_ _ _} _ {_ _ _ _} _ _ _ m => m)⟩

end
end Twin.Relay

