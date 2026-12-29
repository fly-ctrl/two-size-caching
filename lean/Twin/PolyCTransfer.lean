import Twin.PolyCOps

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {s : Store} {i j k : ℕ}

def adjust (b : Bool) (v u : ℕ) := if b then v+u else v-u
def inc (b : Bool) (k : ℕ) := if b then Act.up k else Act.down k
def transfer (b : Bool) (i j : ℕ) :=
  Cmd.repeat (.pos j) true (.seq (.act (.down j)) (.act (inc b i)))

theorem inc_step (x : Input) (s : Store) (b : Bool) (i n : ℕ) :
    Exec x (.act (inc b i)) (s.set i n) (s.set i (adjust b n 1)) 1 := by
  cases b
  · have h := Exec.act (x:=x) (.down i) (s.set i n)
    simp only [Act.tick,Store.get,Store.twice] at h
    exact h
  exact up _ _ _ _

theorem run_transfer (x : Input) (b : Bool) (d : i≠j) (s : Store) (v u : ℕ) :
    Exec x (transfer b i j) ((s.set i v).set j u)
      ((s.set i (adjust b v u)).set j 0) (u*4+1) := by
  induction u generalizing v with
  | zero =>
    have e : adjust b v 0=v := by cases b <;> simp [adjust]
    rw [e]
    apply Exec.done
    simp [Test.eval]
  | succ u ih =>
    have a := down x (s.set i v) j u
    have c := inc_step x (s.set j u) b i v
    rw [Store.swap _ _ _ d.symm, Store.swap _ _ _ d.symm] at c
    have f := ih (adjust b v 1)
    have e : adjust b (adjust b v 1) u=adjust b v (u+1) := by
      cases b <;> simp only [adjust,Bool.false_eq_true,↓reduceIte] <;> omega
    rw [e] at f
    unfold transfer at *
    exact (Exec.more (by simp [Test.eval]) (a.seq c) f).mono (by omega)

theorem combine (x : Input) (b : Bool) (h : s.reg (k+1)=0) (v u : ℕ) :
    Exec x (transfer b k (k+1)) ((s.set k v).set (k+1) u)
      (s.set k (adjust b v u)) (u*4+1) := by
  have g : (s.set k (adjust b v u)).reg (k+1)=0 := by
    rw [Store.other _ _ (by omega),h]
  have z := run_transfer x b (i:=k) (j:=k+1) (by omega) s v u
  rw [Store.same g] at z
  exact z

end Counter

end
end Twin.Poly
