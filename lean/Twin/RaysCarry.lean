import Twin.RaysPlans

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

variable {s : Spec} {n C : ℕ} {V W U : Row n}

def Carry (A : Block s n) (C : ℕ) (V W : Row n) (debt : ℕ) :=
  ∀ t, ∃ p d, Housed (A.out t) C t (t+A.duration) V W p d ∧
    ((A.out t).N.gain s p + debt)*s.scale = A.duration*C

theorem free {A : Block s n} (a : A.Plan C V W 0) : Carry A C V W 0 := by
  simpa only [Carry,Block.Plan,zero_mul] using a

theorem Carry.seq {A B : Block s n} {d e : ℕ}
    (a : Carry A C V W d) (b : Carry B C W U e) : Carry (A.seq B) C V U (d+e) := by
  intro t
  obtain ⟨p,f,h,x⟩ := a t
  obtain ⟨q,g,w,y⟩ := b (t+A.duration)
  refine ⟨Sum.elim p q, Sum.elim f g,?_,?_⟩
  · simp only [Block.seq,← Nat.add_assoc]
    exact h.sum w (A.good t) (B.good _) (A.moves _) (B.moves _)
  have k := Block.combined (A.out t).N (B.out (t+A.duration)).N s p q
  change ((_ + _)*_) = (A.duration+B.duration)*C
  exact (congrArg (fun v => (v+(d+e))*s.scale) k).trans (by
    rw [add_mul A.duration,←x,←y]
    ring)

structure Switch (s : Spec) (M : Finset (Fin n)) (V W : Row n) (a b : Fin n) : Prop where
  left : a.val=0
  right : b.val=1
  va : V a=s.L
  vb : V b=2*s.L
  wa : W a=2*s.L
  wb : W b=s.L
  fixed : ∀ j,j≠a → j≠b → V j=W j
  early : ∀ t,Mix.mid s M t b < Mix.mid s M t a
  low : ∀ t,s.time ((Mix.last s M t).task a).d=min s.x s.y
  high : ∀ t,s.time ((Mix.last s M t).task b).d=max s.x s.y

end

end Twin.Rays
