import Twin.RaysFinal

open Twin Twin.Capsule Twin.Rays Twin.Seam

def asRow {v} (a b c : Fin v) : Triple v :=
  fun j => if j=0 then a else if j=1 then b else c

def decodeRows (v : ℕ) : List ℕ → Option (List (Triple v))
  | [] => some []
  | i::j::k::l => do
    if h : i<v ∧ j<v ∧ k<v then
      return asRow ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ :: (← decodeRows v l)
    none
  | _ => none

def sample {v} (s : Spec) (G : CNF.Source v) (i j : ℕ) (h : Tier s i j) : List (List ℕ) :=
  let F := repeatAll s (Make.formula G)
  let A : Start.Setup s (2*CNF.mass G) := ⟨i,j,h⟩
  let P := feed s F
  let L := orderBy P.num.code P.num.unique Finset.univ
  let x := startAmounts s F 0
  let Z (r) := [A.path.l r,A.path.r r,A.path.size r]
  [[capacity s (2*CNF.mass G),Make.U G s,Make.V G s,gap s,A.cut,Seam.split s F,
    Make.jobsAt G s,Make.quadratic s],
   (List.finRange _).flatMap (fun e => Z (.inl e)) ++
    (List.finRange _).flatMap (fun e => Z (.inr e)),
   L.flatMap fun r => [P.lo r,P.hi r,P.d r,P.fee r,x r]]

def runRays (args : String) : IO Unit := do
  let some (a::b::x::y::n::i::j::L) := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,n,i,j,rows"
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    let some r := decodeRows (2*n) L | throw <| IO.userError "literals"
    let G : CNF.Source n := r.map fun c j =>
      (⟨(c j).val/2,by have := (c j).isLt;omega⟩,decide ((c j).val%2=0))
    if t : a*i+b*j+a.gcd b=2*s.L ∧ a*i+b*j<2*s.L ∧ s.L+a≤a*i then
      IO.println (sample s G i j ⟨t.1,t.2.1,t.2.2⟩)
    else throw <| IO.userError "tier"
  else throw <| IO.userError "sizes"

def main (args : List String) : IO Unit := args.forM runRays
