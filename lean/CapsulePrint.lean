import Twin.MistComplete

open Twin Twin.Capsule

def asRow {v} (a b c : Fin v) : Triple v :=
  fun j => if j=0 then a else if j=1 then b else c

def decodeRows (v : ℕ) : List ℕ → Option (List (Triple v))
  | [] => some []
  | i::j::k::l => do
    if h : i<v ∧ j<v ∧ k<v then
      return asRow ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ :: (← decodeRows v l)
    none
  | _ => none

def one {v} (s : Spec) (F : Formula v) : List (List ℕ) :=
  let A := circuit s F
  let G := A.out 0
  let P := G.print s (Cols v+3)
  let L := orderBy P.num.code P.num.unique Finset.univ
  let x := Mist.amounts s F
  [[capacity s v,target s F,A.duration,jobs s F],
   L.flatMap fun i => [P.lo i,P.hi i,P.d i,P.fee i,x i]]

def runCapsule (args : String) : IO Unit := do
  let some (a::b::x::y::n::k::m::L) := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,n,border,bit,rows"
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    if m=0 then
      let some r := decodeRows n L | throw <| IO.userError "indices"
      IO.println (one s (v:=n) ⟨r.take k,r.drop k⟩)
    else
      let some r := decodeRows (2*n) L | throw <| IO.userError "literals"
      let G : CNF.Source n := r.map fun c j =>
        (⟨(c j).val/2,by have := (c j).isLt;omega⟩,decide ((c j).val%2=0))
      IO.println (one s (CNF.build G))
  else throw <| IO.userError "sizes"

def main (args : List String) : IO Unit := args.forM runCapsule
