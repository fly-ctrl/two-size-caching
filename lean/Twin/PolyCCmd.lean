import Twin.PolyCState

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

inductive Act
  | skip
  | up (k : ℕ)
  | down (k : ℕ)
  | put (k : ℕ) (b : Bool)
  deriving DecidableEq

def Act.tick (s : Store) : Act → Store
  | .skip => s
  | .up k => s.set k (s.reg k+1)
  | .down k => s.set k (s.reg k-1)
  | .put k b => s.put k b

inductive Test
  | pos (k : ℕ)
  | lt (i j : ℕ)
  | blank (k : ℕ)
  | bit (k : ℕ)
  | guess (k : ℕ)
  deriving DecidableEq

def peek (l : Data) : ℕ → Bool :=
  List.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
    (fun a _ f i => Nat.casesOn i a f) l
theorem peek_eq (l : Data) (j : ℕ) : peek l j=l.getD j false := by
  induction l generalizing j with
  | nil => simp [peek,List.getD_eq_getElem?_getD]
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change peek l j=_
      simp [ih,List.getD_eq_getElem?_getD]

def Test.eval (x : Input) (s : Store) : Test → Bool
  | .pos k => decide (0<s.reg k)
  | .lt i j => decide (s.reg i<s.reg j)
  | .blank k => decide (x.data.length≤s.reg k)
  | .bit k => peek x.data (s.reg k)
  | .guess k => x.guess (s.reg k)

inductive Cmd
  | act (a : Act)
  | seq (a b : Cmd)
  | branch (t : Test) (a b : Cmd)
  | repeat (t : Test) (b : Bool) (a : Cmd)
  deriving DecidableEq

inductive Exec (x : Input) : Cmd → Store → Store → ℕ → Prop
  | act (a : Act) (s : Store) : Exec x (.act a) s (a.tick s) 1
  | seq {a b : Cmd} {s t v : Store} {i j : ℕ} :
      Exec x a s t i → Exec x b t v j → Exec x (.seq a b) s v (i+j+1)
  | yes {t : Test} {a b : Cmd} {s v : Store} {i : ℕ} :
      t.eval x s=true → Exec x a s v i → Exec x (.branch t a b) s v (i+1)
  | no {t : Test} {a b : Cmd} {s v : Store} {i : ℕ} :
      t.eval x s=false → Exec x b s v i → Exec x (.branch t a b) s v (i+1)
  | done {t : Test} {a : Cmd} {b : Bool} {s : Store} :
      t.eval x s≠b → Exec x (.repeat t b a) s s 1
  | more {t : Test} {a : Cmd} {b : Bool} {s u v : Store} {i j : ℕ} :
      t.eval x s=b → Exec x a s u i → Exec x (.repeat t b a) u v j →
      Exec x (.repeat t b a) s v (i+j+1)
  | mono {c : Cmd} {s v : Store} {i j : ℕ} :
      Exec x c s v i → i≤j → Exec x c s v j

theorem Act.small (a : Act) {s : Store} {k : ℕ} (e : s.small k) :
    (a.tick s).small (k+1) := by
  cases a with
  | skip => exact e.mono (Nat.le_succ _)
  | up i => exact (e.mono (Nat.le_succ _)).set _ (Nat.succ_le_succ (e _))
  | down i =>
    exact (e.mono (Nat.le_succ _)).set i
      ((Nat.sub_le _ 1).trans ((e i).trans (Nat.le_succ _)))
  | put i b => exact e.mono (Nat.le_succ _)

theorem Exec.small {x : Input} {s u : Store} {c : Cmd} {i k : ℕ}
    (a : Exec x c s u i) (h : s.small k) : u.small (k+i) := by
  induction a generalizing k with
  | act a s => exact a.small h
  | seq a b u v => exact (v (u h)).mono (by omega)
  | yes _ _ v | no _ _ v => exact (v h).mono (by omega)
  | done _ => exact h.mono (by omega)
  | more _ _ _ u v => exact (v (u h)).mono (by omega)
  | mono _ g v => exact (v h).mono (by omega)

end Counter

end
end Twin.Poly
