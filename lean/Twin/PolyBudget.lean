import Twin.PolyTerm

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

inductive Bound
  | fixed (k : ℕ)
  | scale
  | add (p q : Bound)
  | mul (p q : Bound)

instance : Add Bound := ⟨Bound.add⟩
instance : Mul Bound := ⟨Bound.mul⟩

namespace Bound
def eval : Bound → ℕ → ℕ
  | .fixed k, _ => k
  | .scale, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

theorem add_eq (p q : Bound) (n) : (p+q).eval n = p.eval n + q.eval n := rfl
theorem mul_eq (p q : Bound) (n) : (p*q).eval n = p.eval n * q.eval n := rfl

def plug (q : Bound) : Bound → Bound
  | .fixed k => fixed k
  | .scale => q
  | .add a b => q.plug a + q.plug b
  | .mul a b => q.plug a * q.plug b

theorem compose (p q : Bound) (n : ℕ) :
    (q.plug p).eval n=p.eval (q.eval n) := by
  induction p <;> simp_all only [plug,eval,add_eq,mul_eq]

theorem mono (p : Bound) {x y : ℕ} (q : x≤y) : p.eval x≤p.eval y := by
  induction p <;> simp only [eval] <;> first | exact le_rfl | assumption | apply Nat.add_le_add <;> assumption | apply Nat.mul_le_mul <;> assumption

theorem power (p : Bound) : ∃ d : ℕ, ∀ n, p.eval n ≤ (n+2)^d := by
  induction p with
  | fixed k =>
    refine ⟨k,fun n => ?_⟩
    exact (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) k)
  | scale =>
    exact ⟨1,fun n => by simp [eval]⟩
  | add p q u v =>
    obtain ⟨a,h⟩ := u
    obtain ⟨b,g⟩ := v
    refine ⟨max a b+1,fun n => ?_⟩
    have hh := (h n).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
    have gg := (g n).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
    rw [eval,pow_succ,Nat.mul_add]
    omega
  | mul p q u v =>
    obtain ⟨a,h⟩ := u
    obtain ⟨b,g⟩ := v
    exact ⟨a+b,fun n => by rw [eval,pow_add];exact Nat.mul_le_mul (h n) (g n)⟩
end Bound

namespace Term
open Twin.Poly.Bound
def estimate : Term → Bound
  | .lit k => fixed (1+k)
  | .var _ => fixed 1 + scale
  | .read a => fixed 1 + scale + estimate a
  | .bin _ a b => let x := estimate a
                  let y := estimate b
                  fixed 1 + (x+y+x*y) + (x+y)
  | .cond c a b => fixed 1 + (estimate a + estimate b) +
                      (estimate c + estimate a + estimate b)
  | .loop n b => let x := estimate n
                 let y := x * (scale+x).plug (estimate b)
                 fixed 1 + y + (x+y)

end Term

end
end Twin.Poly
