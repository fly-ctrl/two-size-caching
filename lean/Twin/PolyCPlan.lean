import Twin.PolyCQueue

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def Act.last : Act → ℕ
  | .skip => 0
  | .up k | .down k | .put k _ => k
def Test.last : Test → ℕ
  | .pos k | .blank k | .bit k | .guess k => k
  | .lt i j => max i j

def Inst.last {Q : Type} (j : Inst Q) :=
  max j.op.last (match j.jump with | none => 0 | some t => t.last)

def PC (c : Cmd) := ↥(labels c)
instance (c : Cmd) : Fintype (PC c) := inferInstanceAs (Fintype ↥(labels c))
instance (c : Cmd) : DecidableEq (PC c) := inferInstanceAs (DecidableEq ↥(labels c))

variable {c : Cmd}

def PC.code (q : PC c) : Queue := q.val
def entry (c : Cmd) : PC c := ⟨[c],mem_insert_of_mem (own c _)⟩
def stop (c : Cmd) : PC c := ⟨[],mem_insert_self _ _⟩

theorem PC.ext {p q : PC c} (e : p.code=q.code) : p=q := Subtype.ext e

def PC.inst (q : PC c) : Inst (PC c) :=
  let a := unfoldOne q.code
  let h := closed c q.code q.property
  ⟨a.op,a.jump,⟨a.yes,h.1⟩,⟨a.no,h.2⟩⟩
theorem PC.simple (q : PC c) {t : Test} (h : q.inst.jump=some t) : q.inst.op=.skip := by
  change (unfoldOne q.code).jump=some t at h
  change (unfoldOne q.code).op=_
  generalize q.code=u at *
  cases u with
  | nil => contradiction
  | cons a l =>
    cases a with
    | act | seq => contradiction
    | branch => rfl
    | «repeat» _ b => cases b <;> rfl

def registers (c : Cmd) := (univ : Finset (PC c)).sup (fun q => q.inst.last)+1

theorem reg_pos (c : Cmd) : 0<registers c := Nat.succ_pos _
theorem PC.fits (q : PC c) : q.inst.last < registers c :=
  Nat.lt_succ_of_le (le_sup (f:=fun q : PC c => q.inst.last) (mem_univ q))

def advance (x : Input) (p : PC c × Store) :=
  ((p.1.inst.dest x p.2),p.1.inst.op.tick p.2)

theorem advance_eq (x : Input) (p : PC c × Store) :
    ((advance x p).1.code,(advance x p).2) = next x (p.1.code,p.2) := by
  unfold advance next
  simp only [Inst.dest,apply_ite PC.code]
  rfl

theorem trace (x : Input) (p : PC c × Store) (n : ℕ) :
    (((advance x)^[n] p).1.code,((advance x)^[n] p).2)=(next x)^[n] (p.1.code,p.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',advance_eq,ih]

theorem from_init {x : Input} {u : Store} {n : ℕ} (p : Exec x c init u n) :
    ∃ k, k≤n ∧ (advance x)^[k] (entry c,init)=(stop c,u) := by
  obtain ⟨k,e,g⟩ := execute p []
  have a := (trace x (entry c,init) k).trans g
  exact ⟨k,e,Prod.ext (PC.ext (Prod.mk.inj a).1) (Prod.mk.inj a).2⟩

end Counter

end
end Twin.Poly
