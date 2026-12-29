import Twin.PolyCTimeClass

/-! Differential driver for the typed finite machine and unary bit strings.
    Indexing of the finite alphabet by naturals is immaterial to this driver. -/
open Twin Twin.Poly Twin.Poly.Counter

namespace Driver

def lines (u : Data) := String.ofList (u.map fun b => if b then '1' else '0')
def read (s : String) : Data := s.toList.map fun c => c=='1'

def graph (a : String) : IO Unit := do
  let some [n,m,k,j,l,u,v] := (a.splitOn ",").mapM String.toNat?
    | throw (IO.userError "bad graph")
  if h : 0<j ∧ j<l ∧ 0<u ∧ 0<v then
    let g : Graph n := fun r b => m.testBit (r.val*n+b.val)
    let s : Spec := ⟨j,l,u,v,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    for w in [Want.path,.cache false,.cache true] do
      IO.println (lines (translate s g k w).code)
  else throw (IO.userError "invalid prices or sizes")

def unique {A : Type} (s : Finset A) : Option A :=
  if h : s.card=1 then
    some (s.choose (fun _ => True) (by simpa using Finset.card_eq_one_iff_existsUnique.mp h))
  else none

def transition {c : Cmd} (w : Option Data) (q : Phase c) (z : Marked c) (i : ℕ) :
    Option (Motion c) :=
  let e := edges w.isSome q z
  match q,w with
  | .guess,some v =>
    let r : Motion c := match v[i]? with
      | some b => (.guess,z.guess b,2)
      | none => (.back (entry c),z,0)
    if r∈e then some r else none
  | _,_ => unique e

def negate (j : ℕ) : Cmd :=
  let core := Cmd.repeat (.pos 0) true
    (.seq (.act (.down 0))
      (.branch (.bit 0) (.act (.put 0 false)) (.act (.put 0 true))))
  .seq (Counter.length 0) (.seq (.act (if j=0 then .skip else
    if j=1 then .up 0 else .down 0)) core)

def checkGuess : Cmd :=
  let fail := Cmd.act (.up 0)
  let keep := Cmd.act .skip
  let matchBit := Cmd.branch (.bit 1)
    (.branch (.guess 1) keep fail) (.branch (.guess 1) fail keep)
  .seq (Counter.length 1) (.repeat (.pos 1) true (.seq (.act (.down 1)) matchBit))

def echo : Cmd :=
  Cmd.seq (Counter.length 1)
    (.repeat (.lt 0 1) true
      (.seq (.branch (.bit 0) (.act (.put 0 true)) (.act (.put 0 false)))
        (.act (.up 0)))) |>.seq (clear 0)

def run (c : Cmd) (x : Data) (w : Option Data) : IO Unit := do
  let K := registers c
  let mut t := fun i => bare K x[i]?
  let mut q : Phase c := .boot
  let mut i := 0
  let mut high := x.length
  for step in [0:5000] do
    if q=.win ∨ q=.lose then
      if i≠0 ∨ (edges w.isSome q (t i)).card≠0 then
        throw (IO.userError "bad halt")
      let mut result := []
      let mut endSeen := false
      if w.isNone then
        for j in [0:high+2] do
          let z := t j
          if z≠bare K z.orig then throw (IO.userError "uncleared track")
          match z.orig with
          | some b =>
            if endSeen then throw (IO.userError "blank inside output")
            result := b::result
          | none => endSeen := true
      IO.println s!"{step},{high},{if q=.win then 1 else 0},{lines result.reverse}"
      return
    let some (q',z,d) := transition w q (t i) i
      | throw (IO.userError "missing or ambiguous step")
    t := Function.update t i z
    i := TM.move i d
    high := max high i
    q := q'
  throw (IO.userError "timeout")

def one (s : String) : IO Unit := do
  match s.splitOn ":" with
  | ["graph",a] => graph a
  | ["read",b] =>
    let x := read b
    IO.println (unpack x)
  | ["copy",b] => run echo (read b) none
  | ["flip",b,d] => run (negate d.toNat!) (read b) none
  | ["match",b,g] => run checkGuess (read b) (some (read g))
  | _ => throw (IO.userError "invalid request")
end Driver

def main (args : List String) : IO Unit := args.forM Driver.one
