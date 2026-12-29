import Twin.CapsulePlace

namespace Twin.Capsule
open Finset Row

namespace Block
variable {s : Spec} {n C : ℕ}

def Plan (A : Block s n) (C : ℕ) (V W : Row n) (debt : ℕ) :=
  ∀ t, ∃ p d, Housed (A.out t) C t (t+A.duration) V W p d ∧
    ((A.out t).N.gain s p + debt*s.ca)*s.scale = A.duration*C

theorem combined (A B : Net) (s : Spec) (p : A.Pick) (q : B.Pick) :
    (A.plus B).gain s (Sum.elim p q) = A.gain s p+B.gain s q :=
  Net.eval_plus (N:=A) (M:=B) (Sum.elim p q) (fun e => s.fee e.d)

theorem Plan.seq {A B : Block s n} {V W U : Row n} {d e : ℕ}
    (a : A.Plan C V W d) (b : B.Plan C W U e) : (A.seq B).Plan C V U (d+e) := by
  intro t
  obtain ⟨p,f,h,x⟩ := a t
  obtain ⟨q,g,w,y⟩ := b (t+A.duration)
  refine ⟨Sum.elim p q, Sum.elim f g,?_,?_⟩
  · simp only [Block.seq,← Nat.add_assoc]
    exact h.sum w (A.good t) (B.good _) (A.moves _) (B.moves _)
  have k := combined (A.out t).N (B.out (t+A.duration)).N s p q
  change ((_ + _)*_) = (A.duration+B.duration)*C
  exact (congrArg (fun v => (v+(d+e)*s.ca)*s.scale) k).trans (by
    rw [add_mul A.duration,←x,←y]
    ring)
end Block

end Twin.Capsule
