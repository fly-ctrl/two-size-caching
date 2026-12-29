import Twin.PledgeFinal

open Twin Twin.Capsule Twin.Poly

def asRow {v} (a b c : Fin v) : Triple v :=
  fun j => if j=0 then a else if j=1 then b else c

def decodeRows (v : ℕ) : List ℕ → Option (List (Triple v))
  | [] => some []
  | i::j::k::l => do
    if h : i<v ∧ j<v ∧ k<v then
      return asRow ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ :: (← decodeRows v l)
    none
  | _ => none


def fieldsOf (F : File) := F.C::F.Z::F.n::(F.W.sizes++F.W.trace)

def binaryText (d : Data) :=
  d.foldl (fun z b => z.push (if b then '1' else '0')) ""

def runRelay (args : String) : IO Unit := do
  let some (a::b::x::y::mode::n::L) := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,mode,n,rows"
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    if mode<2 then
      let some r := decodeRows (2*n) L | throw <| IO.userError "literals"
      let G : CNF.Source n := r.map fun c j =>
        (⟨(c j).val/2,by have := (c j).isLt;omega⟩,decide ((c j).val%2=0))
      let P := Relay.exportPath s G
      let W := Relay.exportCache s G
      let Y := Relay.exportLP s G
      let E := Pledge.answer s G
      if mode=0 then IO.println [fieldsOf P,fieldsOf W,Y,E]
      else
        IO.println (binaryText P.code)
        IO.println (binaryText W.code)
        IO.println (binaryText (pack Y))
        IO.println (binaryText (pack E))
    else
      let C::Z::m::R := L | throw <| IO.userError "file"
      let F : File := ⟨⟨R.take n,(R.drop n).take m⟩,C,Z⟩
      let cert := cell (R.drop (n+m))
      IO.println [(Relay.examine F s false cert).toNat,(Relay.examine F s true cert).toNat]
  else throw <| IO.userError "sizes"

def main (args : List String) : IO Unit := args.forM runRelay
