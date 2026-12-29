import Twin.PolyCSeek

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

inductive Mode (Q : Type)
  | boot
  | guess
  | scan (q : Q)
  | paint (q : Q)
  | back (q : Q)
  | sweep
  | rewind
  | win
  | lose
  deriving DecidableEq, Fintype

abbrev Phase (c : Cmd) := Mode (PC c)

def shell {K : ℕ} (l : Letter K) := {bare K l.out with home:=l.home}
def eof {K : ℕ} (l : Letter K) := l.orig.isNone && l.out.isNone

abbrev Marked (c : Cmd) := Letter (registers c)
abbrev Motion (c : Cmd) := Arrow (Phase c) (Marked c)

variable {c : Cmd}

def Act.spot (s : Store) : Act → ℕ
  | .skip => 0
  | .put k _ | .up k | .down k => s.reg k
def Act.here {K : ℕ} (l : Letter K) : Act → Bool
  | .skip => true
  | .put k _ | .up k | .down k => l.mark k

def perform (q : PC c) (l : Marked c) : Act → Motion c
  | .skip => (.back q.inst.yes,l,0)
  | .put _ b => (.back q.inst.yes,l.print b,0)
  | .up k => (.paint q,l.alter k false,2)
  | .down k => (.paint q,l.alter k false,1)

def stepCmd (q : PC c) (l : Marked c) : Motion c :=
  match q.inst.jump with
  | none => if q.inst.op.here l then perform q l q.inst.op else (.scan q,l,2)
  | some t =>
    if t.here l then (.back (if t.pass l then q.inst.yes else q.inst.no),l,0)
    else (.scan q,l,2)

def edges (allow : Bool) : Phase c → Marked c → Finset (Motion c)
  | .boot,l => {(if allow then .guess else .scan (entry c),l.first,0)}
  | .guess,l => if allow then
      {(.guess,l.guess true,2),(.guess,l.guess false,2),(.back (entry c),l,0)}
    else ∅
  | .scan q,l => {if q=stop c then
      (if l.mark 0 then (if allow then .win else .sweep) else .lose,l,0) else stepCmd q l}
  | .paint q,l => {(.back q.inst.yes,l.alter q.inst.op.last true,0)}
  | .back q,l => {if l.home then (.scan q,l,0) else (.back q,l,1)}
  | .sweep,l => {if eof l then (.rewind,shell l,0) else (.sweep,shell l,2)}
  | .rewind,l => {if l.home then (.win,bare _ l.orig,0) else (.rewind,l,1)}
  | .win,_ | .lose,_ => ∅

noncomputable def engine (c : Cmd) (allow : Bool) : Device (Phase c) (Marked c) :=
  ⟨stamp _,.boot,.win,edges allow⟩

noncomputable def machine (c : Cmd) (allow : Bool) := (engine c allow).machine

theorem deterministic (c : Cmd) : Deterministic (machine c false) := by
  apply Device.unique
  intro q l r y u v
  cases q <;> simp only [engine,edges,Bool.false_eq_true,↓reduceIte,mem_singleton,
    notMem_empty] at y v <;> grind

end Counter

end
end Twin.Poly
