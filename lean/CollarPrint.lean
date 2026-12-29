import Twin.CollarBoundary

open Twin Twin.Poly

def bits (v : Data) :=
  v.foldl (fun z b => z.push (if b then '1' else '0')) ""

def render (w : String) : IO Unit := do
  let some (a::b::x::y::c::ts) := (w.splitOn ",").mapM String.toNat?
    | throw (IO.userError "expected sizes, prices and capacity")
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y ∧ b≤c then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    match ts with
    | [0,n,q,z] =>
      if 2*a>c then throw (IO.userError "need at least two small slots")
      let G : Graph n := fun i j => z.testBit (i.val*n+j.val)
      let F := Collar.file G s (c/a-2) c q
      let v := Binary.entries F
      IO.println v
      IO.println (bits (Binary.fastWrite v))
    | 1::n::u =>
      let F : File := ⟨⟨u.take n,u.drop n⟩,c,0⟩
      IO.println (Collar.Small.payment s F)
    | _ => throw (IO.userError "mode")
  else throw (IO.userError "specification")

def main (args : List String) : IO Unit := args.forM render
