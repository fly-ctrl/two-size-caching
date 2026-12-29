import Twin.PaceSim

namespace Twin.Pace
open Finset Poly
noncomputable section

open Counter
variable {c : Cmd} {x : Data}

def horizon (x : Data) (d : ℕ) := (x.length+3)^d

def width (x : Data) (d : ℕ) := ((x.length+3).log2+1)*(d+1)

theorem bits (x : Data) (d : ℕ) : horizon x d<2^(width x d) := by
  rw [width,Nat.pow_mul,horizon]
  exact (Nat.pow_le_pow_left Nat.lt_log2_self.le d).trans_lt
    (Nat.pow_lt_pow_right
      (show 1<2^((x.length+3).log2+1) from lt_trans (by omega : 1<x.length+3)
        Nat.lt_log2_self) (Nat.lt_succ_self _))

theorem all_steps {x y : Data} {d : ℕ} (h : y.length≤horizon x d) :
    (y.length+1)*(horizon x d+1) ≤ horizon x (2*(d+1)) := by
  have a : horizon x d+1≤(x.length+3)^(d+1) := by
    rw [horizon,Nat.pow_succ]
    have := Nat.pow_pos (show 0<x.length+3 by omega) (n:=d)
    rw [Nat.mul_add]
    omega
  rw [Nat.two_mul]
  unfold horizon
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (le_trans (Nat.succ_le_succ h) a) a

/-- Output successive addressed bits through the first absent
bit, restarting the same fixed finite-control device at each
index. Its tick reads only the input and its local configuration. -/
def Prints (c : Cmd) (d : ℕ) (x y : Data) :=
  y.length≤horizon x d ∧
  (y.length+1)*(horizon x d+1) ≤ horizon x (2*(d+1)) ∧
  ∀ i, i≤y.length →
    (watch c x i (horizon x d)).label=stop c ∧
    (watch c x i (horizon x d)).bit=y[i]? ∧
    ∀ t, t≤horizon x d →
      i<2^(width x d) ∧ t<2^(width x d) ∧
        ∀ j, (watch c x i t).reg j<2^(width x d)

theorem program (P : Program) :
    ∃ (c : Cmd) (d : ℕ), ∀ x, Prints c d x (P.emit x) := by
  obtain ⟨c,p,g⟩ := writeRun P
  obtain ⟨e,v⟩ := p.power
  obtain ⟨f,h⟩ := P.time
  refine ⟨c,max e f,fun x => ?_⟩
  have a : p.eval x.length≤horizon x (max e f) := (v _).trans
    ((Nat.pow_le_pow_left (by omega : x.length+2≤x.length+3) e).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left e f)))
  have b : (P.emit x).length≤horizon x (max e f) := (h x).1.trans
    ((h x).2.trans (Nat.pow_le_pow_right (by omega) (le_max_right e f)))
  refine ⟨b,all_steps b,fun i hi => ?_⟩
  have z := printed (g (input x)) a i
  exact ⟨z.1,z.2,fun t ht => ⟨(hi.trans b).trans_lt (bits _ _),ht.trans_lt (bits _ _),
      fun j => ((bounded i t j).trans ht).trans_lt (bits _ _)⟩⟩

end
end Twin.Pace
