import Twin.AmountComplete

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

def values (s : Spec) (H Z : ℕ) : List (List ℕ) :=
  [[Gap.smallest s,Amount.common s Z,Amount.smallCount s H Z,Amount.largeCount s H Z],
   (Amount.list s).sort]

def formula {v} (s : Spec) (G : CNF.Source v) (n : ℕ) : List (List ℕ) :=
  let F := Seam.Key.homogeneous (Seam.Key.pad G n)
  let w := 2*CNF.mass (Seam.Key.pad G n)
  let B := Seam.body s F
  let P := Seam.feed s F
  let L := orderBy P.num.code P.num.unique Finset.univ
  let x := Seam.startAmounts s F 0
  [[capacity s w,target s F,B.duration,Seam.split s F],
   L.flatMap fun i => [P.lo i,P.hi i,P.d i,P.fee i,x i]]

def pairs : List ℕ → Option Gap.Pair
  | [] => some (Gap.Pair.copy ⟨0,2,1,2,1⟩ 0)
  | u::v::d::r::tl => do
    let N := Gap.Pair.copy ⟨u,2,v,2,d⟩ (if r=1 then 1 else -1)
    return N.add (← pairs tl)
  | _ => none

def prepare (s : Spec) (A : Gap.Pair) (T r i j : ℕ) : List (List ℕ) :=
  let n := A.work.count
  let k := Seam.Kit.demand r
  let X := Seam.smallJobs s A T (Seam.left n*s.m)
  let Y := Seam.bigJobs s A T (Seam.right n k*s.h)
  let N := Seam.deck (Seam.scheme A.work s i j X Y) s T
  let P := Seam.slots N
  let L := orderBy P.num.code P.num.unique Finset.univ
  let red := Seam.keep s T (Seam.selectAll A.red s i j X Y)
  let blue := Seam.keep s T (Seam.selectAll A.blue s i j X Y)
  [[k,Seam.row N T,n,N.count], List.ofFn X, List.ofFn Y,
   L.flatMap fun u => [P.lo u,P.hi u,P.d u,(red u).toNat,(blue u).toNat]]

def runAmount (args : String) : IO Unit := do
  let some (a::b::x::y::mode::n::k::L) := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,mode,n,k,..."
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    let s : Spec := ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩
    match mode with
    | 0 => IO.println (values s n k)
    | 1 =>
      let some r := decodeRows (2*n) L | throw <| IO.userError "literals"
      let G : CNF.Source n := r.map fun c j =>
        (⟨(c j).val/2,by have := (c j).isLt;omega⟩,decide ((c j).val%2=0))
      IO.println (formula s G k)
    | _ =>
      let i::j::l := L | throw <| IO.userError "tier"
      let some A := pairs l | throw <| IO.userError "jobs"
      IO.println (prepare s A n k i j)
  else throw <| IO.userError "sizes"

def main (args : List String) : IO Unit := args.forM runAmount
