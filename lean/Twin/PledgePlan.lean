import Twin.RelayExecutable

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {n C u v k l : ℕ} {V W U : Row n} {A B : Block s n}

abbrev Plan (A : Block s n) :=
  ∀ t, (A.out t).N.Pick × ((A.out t).N.Id → ℕ)

def seq (p : Plan A) (q : Plan B) : Plan (A.seq B) := fun t =>
  ⟨Sum.elim (p t).1 (q (t+A.duration)).1, Sum.elim (p t).2 (q (t+A.duration)).2⟩

def Good (p : Plan A) (C : ℕ) (V W : Row n) (k : ℕ) :=
  ∀ t,Housed (A.out t) C t (t+A.duration) V W (p t).1 (p t).2 ∧
    ((A.out t).N.gain s (p t).1 + k*s.ca)*s.scale = A.duration*C

theorem Good.join {p : Plan A} {q : Plan B} (a : Good p C V W k)
    (b : Good q C W U l) : Good (seq p q) C V U (k+l) := by
  intro t
  have c := a t
  have d := b (t+A.duration)
  constructor
  · change Housed _ _ _ (t+(A.duration+B.duration)) _ _ _ _
    rw [← Nat.add_assoc]
    exact c.1.sum d.1 (A.good t) (B.good _) (A.moves _) (B.moves _)
  change (((A.out t).N.plus (B.out (t+A.duration)).N).gain s
    (Sum.elim (p t).1 (q (t+A.duration)).1) + (k+l)*s.ca)*s.scale =
      (A.duration+B.duration)*C
  rw [Block.combined,add_mul A.duration,← c.2,← d.2]
  ring

end
end Twin.Pledge
