import Twin.PolyCTestRun

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def pre (b : ℕ → Bool) (n i : ℕ) := (phase b n (i+1)).set 0 i
theorem pre_top (b : ℕ → Bool) (n i : ℕ) : (pre b n i).reg 0=i := by simp [pre]
theorem pre_empty (b : ℕ → Bool) (n i : ℕ) : (pre b n i).clear 1 := by
  intro j g
  simp only [pre,phase,Store.other _ _ (show j≠0 by omega)]

theorem scratch (x : Input) (b : ℕ → Bool) (n i : ℕ) :
    Exec x (.act (.down 0)) (phase b n (i+1)) (pre b n i) 1 := by
  have h := Exec.act (x:=x) (.down 0) (phase b n (i+1))
  have e : (phase b n (i+1)).reg 0=i+1 := Store.get _ _ _
  rw [Act.tick,e,Nat.add_sub_cancel] at h
  exact h

theorem oneOutput (b : ℕ → Bool) {n i : ℕ} (a : i<n) :
    (pre b n i).put 0 (b i)=phase b n i := by
  have g : Function.update (fun j => if i+1≤j then ink b n j else none) i (some (b i)) =
      fun j => if i≤j then ink b n j else none := by
    funext j
    by_cases c : j=i
    · subst j
      simp [ink,a]
    rw [Function.update_of_ne c]
    split_ifs <;> first | rfl | omega
  unfold Store.put
  rw [pre_top]
  simp only [pre,phase,Store.twice]
  unfold Store.set
  simp only [g]

def pick := Cmd.branch (.pos 1) (.seq (clear 1) (.act (.put 0 false))) (.act (.put 0 true))
theorem pick_spec (x : Input) (s : Store) (e : s.reg 1=0) (k : ℕ) :
    Exec x pick (s.set 1 k) (s.put 0 (decide (k=0))) (k*2+4) := by
  cases k with
  | zero =>
    rw [Store.same e]
    refine (Exec.no ?_ (Exec.act (.put 0 true) s)).mono (by omega)
    simp [Test.eval,e]
  | succ k =>
    have a := (restore x e (k+1)).seq (Exec.act (.put 0 false) s)
    refine (Exec.yes ?_ a).mono (by omega)
    simp [Test.eval]

def digit (t : Term) (x : Input) (i : ℕ) := decide (t.val ((plain x).push i)=0)
def writeBody (c : Cmd) := Cmd.seq (.act (.down 0)) (.seq c pick)
def printer (c : Cmd) := Cmd.repeat (.pos 0) true (writeBody c)

end Counter

end
end Twin.Poly

