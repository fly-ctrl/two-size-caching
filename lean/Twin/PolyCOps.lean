import Twin.PolyCCmd

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {x : Input} {s : Store} {i j k m : ℕ}

def clear (k : ℕ) := Cmd.repeat (.pos k) true (.act (.down k))
def fill (k : ℕ) : ℕ → Cmd
  | 0 => .act .skip
  | n+1 => .seq (fill k n) (.act (.up k))
def copy (j k : ℕ) := Cmd.repeat (.lt k j) true (.act (.up k))
def length (k : ℕ) := Cmd.repeat (.blank k) false (.act (.up k))

theorem up (x : Input) (s : Store) (k n : ℕ) :
    Exec x (.act (.up k)) (s.set k n) (s.set k (n+1)) 1 := by
  simpa only [Act.tick,Store.get,Store.twice] using Exec.act (x:=x) (.up k) (s.set k n)

theorem down (x : Input) (s : Store) (k n : ℕ) :
    Exec x (.act (.down k)) (s.set k (n+1)) (s.set k n) 1 := by
  simpa only [Act.tick,Store.get,Store.twice,Nat.add_sub_cancel] using
    Exec.act (x:=x) (.down k) (s.set k (n+1))

theorem wipe (x : Input) (s : Store) (k n : ℕ) :
    Exec x (clear k) (s.set k n) (s.set k 0) (n*2+1) := by
  induction n with
  | zero =>
    apply Exec.done
    simp [Test.eval]
  | succ n h =>
    unfold clear at *
    exact (Exec.more (by simp [Test.eval]) (down x s k n) h).mono (by omega)

theorem restore (x : Input) (g : s.reg k=0) (n : ℕ) :
    Exec x (clear k) (s.set k n) s (n*2+1) := by
  simpa only [Store.same g] using wipe x s k n

theorem literal (x : Input) (g : s.reg k=0) (n : ℕ) :
    Exec x (fill k n) s (s.set k n) (n*2+1) := by
  induction n with
  | zero => rw [Store.same g]; exact Exec.act _ _
  | succ n h =>
    rw [fill]
    exact (h.seq (up x s k n)).mono (by omega)

theorem raise (t : Test) (b : Bool) (n : ℕ)
    (a : ∀ i, t.eval x (s.set k i)=b ↔ i<n) (g : s.reg k=0) :
    Exec x (.repeat t b (.act (.up k))) s (s.set k n) (n*2+1) := by
  have h (j i : ℕ) (e : i+j=n) :
      Exec x (.repeat t b (.act (.up k))) (s.set k i) (s.set k n) (j*2+1) := by
    induction j generalizing i with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      exact Exec.done (fun r => (Nat.lt_irrefl n) ((a _).mp r))
    | succ j ih =>
      exact (Exec.more ((a i).mpr (by omega)) (up x s k i)
        (ih _ (by omega))).mono (by omega)
  simpa only [Store.same g] using h n 0 (by omega)

theorem clone (x : Input) (g : s.reg k=0) (d : k≠j) :
    Exec x (copy j k) s (s.set k (s.reg j)) (s.reg j*2+1) :=
  raise _ _ _ (fun i => by simp [Test.eval,Store.other _ _ d.symm]) g

theorem count (x : Input) (g : s.reg k=0) :
    Exec x (length k) s (s.set k x.data.length) (x.data.length*2+1) :=
  raise _ _ _ (fun i => by simp [Test.eval]) g

end Counter

end
end Twin.Poly

