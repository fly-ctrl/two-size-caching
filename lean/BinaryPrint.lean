import Twin.BinaryFold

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


def binaryText (d : Data) :=
  d.foldl (fun z b => z.push (if b then '1' else '0')) ""

def showWords (args : String) : IO Unit := do
  let some (a::b::x::y::n::L) := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,n,rows"
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    let some r := decodeRows (2*n) L | throw <| IO.userError "literals"
    let G : CNF.Source n := r.map fun c j =>
      (⟨(c j).val/2,by have := (c j).isLt;omega⟩,decide ((c j).val%2=0))
    let words := [Binary.entries (Relay.exportPath s G),Binary.entries (Relay.exportCache s G),
      Relay.exportLP s G, Pledge.answer s G]
    for v in words do
      let enc := Binary.fastWrite v
      if Binary.tailRead enc != some v then throw <| IO.userError "round trip"
      IO.println (binaryText enc)
  else throw <| IO.userError "sizes"

def single (s : String) : IO Unit := do
  if s.startsWith "_" then
    let val := (s.toList.drop 1).map fun c => c=='1'
    let g : Spec := ⟨1,2,1,2,by decide,by decide,by decide,by decide⟩
    match Binary.tailRead val with
    | some ns => IO.println ns
    | none => IO.println "null"
    IO.println (binaryText (Binary.unwrap g val))
  else showWords s

def main (args : List String) : IO Unit := args.forM single
