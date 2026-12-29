import Twin.CapsuleArea

namespace Twin.Capsule
open Finset Row

namespace Board
variable {A : Board} {s : Spec} {w T C Z : ℕ} {p : A.N.Pick} {home : A.N.Id → ℕ}
    (h : A.N.Good s w 0 T)

theorem weaker {I : Type} [Fintype I] {L : Line I} {x : I → Bool} {f : Bool}
    (m : L.Possible f x C) : L.Possible false x C := by
  intro e
  apply le_trans _ (m e)
  unfold Line.service
  apply sum_le_sum
  intro i _
  split
  next g =>
    rw [if_pos (.inr (g.resolve_left (fun a => Bool.false_ne_true a.1)))]
  exact Nat.zero_le _

include h in
theorem decode (e : T*C=Z*s.scale) (r : (A.print s w).raw.PathYes s C Z) :
    ∃ p,A.N.Packed p C 0 T := by
  obtain ⟨x,y,b⟩ := r
  refine ⟨x,(h.packed_iff _).mpr ⟨fits h y,?_⟩⟩
  rw [e,mul_comm Z]
  exact Nat.mul_le_mul_left _ b

theorem relax (ne : Nonempty A.N.Id) {f : Bool}
    (r : (word h).input.CacheYes s f C ((A.print s w).raw.budget s Z)) :
    (A.print s w).raw.PathYes s C Z := by
  rw [← (word h).bypass ne,(word h).cache_iff ne]
  obtain ⟨u,p,l⟩ := ((word h).cache_iff ne f C Z).mp r
  exact ⟨u,weaker p,l⟩
end Board

namespace Block
variable {s : Spec} {n C Z k : ℕ} {V U : Row n} {A : Block s n}
def path (A : Block s n) := ((A.out 0).print s (n+3)).raw
theorem valid (A : Block s n) : A.path.Word s := Board.word (A.good 0)
def realize (A : Block s n) (C Z k : ℕ) :=
  ∃ p d,A.path.value s p+k*s.ca=Z ∧
    ∀ f, A.valid.input.Run f C (A.path.retain p) ∧
      A.valid.input.Places f (A.path.retain p) C d

theorem Plan.witness (q : A.Plan C V U k) (e : A.duration*C=Z*s.scale) : A.realize C Z k := by
  obtain ⟨p,d,m,g⟩ := q 0
  refine ⟨p,d,Nat.eq_of_mul_eq_mul_right s.scale_pos (g.trans e),?_⟩
  intro f
  exact ⟨A.valid.inject (Board.possible (A.good 0) m.toStored f),
    Board.places (A.good 0) m.toStored f⟩

theorem realize.static (g : A.realize C Z k) (f : Bool) :
    A.valid.input.Static s f C (A.path.budget s Z+k*s.ca) := by
  obtain ⟨p,d,u,q⟩ := g
  obtain ⟨x,y⟩ := q f
  refine ⟨_,d,x,y,?_⟩
  have i := A.valid.bill x
  rw [A.valid.hits_retain] at i
  unfold Line.budget
  omega
end Block

end Twin.Capsule

