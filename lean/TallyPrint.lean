import Twin.TallyCompute

open Twin

def prices (s : Spec) (V m q : ℕ) : List (List ℕ) :=
  let Z := Tally.measure s V m
  let n := Tally.formulaCount s V q
  let D := Tally.table s (s.ca*s.cb)
  [[Gap.smallest s,Tally.holeCost s,Tally.rate s,Z,n,Tally.read s V n,
    Amount.smallCount s V Z,Amount.largeCount s V Z],D.sort]

def runTally (args : String) : IO Unit := do
  let some [a,b,x,y,V,m,q] := (args.splitOn ",").mapM String.toNat?
    | throw <| IO.userError "expected a,b,A,B,V,total,satisfied"
  if h : 0<a ∧ a<b ∧ 0<x ∧ 0<y then
    IO.println (prices ⟨a,b,x,y,by omega,by omega,by omega,by omega⟩ V m q)
  else throw <| IO.userError "sizes"

def main (args : List String) : IO Unit := args.forM runTally
