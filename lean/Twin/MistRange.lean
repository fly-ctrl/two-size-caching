import Twin.MistRaw

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

open Pier
variable {A : Capsule.Board} {s : Spec} {w T C : ℕ} {x : Vector A.N}
    (h : A.N.Good s w 0 T)

def checkpoint (A : Capsule.Board) (w : ℕ) (e : A.N.Id × Bool) :=
  if e.2 then A.hi w e.1-1 else A.lo w e.1

include h in
theorem owner (e : A.N.Id × Bool) : covers A w (checkpoint A w e) e.1 := by
  have g : A.lo w e.1<A.hi w e.1 :=
    Rank.radix (h.bounds e.1).2.1 (Nat.lt_succ_of_le (h.cols e.1).1)
  unfold covers checkpoint
  split <;> omega

theorem monotone {I : Type} [Fintype I] {V : Views I} {e g : I × Bool}
    (u : V.raw.atTime e≤V.raw.atTime g) : V.tag e≤V.tag g :=
  le_of_not_gt fun a => u.not_gt (Rank.lt V.tag V.num.events a)

theorem covered {e : A.N.Id × Bool} {i : A.N.Id}
    (v : (A.print s w).raw.active ((A.print s w).raw.atTime e) i) :
    covers A w (checkpoint A w e) i := by
  have a := monotone (V:=A.print s w) (e:=(i,false)) v.1
  have b := monotone (V:=A.print s w) (g:=(i,true)) v.2.le
  simp only [Views.tag,Capsule.Board.print,Bool.false_eq_true,↓reduceIte] at a b
  unfold covers checkpoint
  split_ifs at * <;> omega

theorem sponsor (p : Screen A x) (e : A.N.Id × Bool)
    (m : x e.1≠(A.N.job e.1).d) :
    ∃ j,j≠e.1 ∧ A.N.job j=A.N.job e.1 ∧ x j=(A.N.job j).d ∧
      ¬(A.print s w).raw.active ((A.print s w).raw.atTime e) j := by
  obtain ⟨a,j,b,d,v⟩ := p.lead e.1 m
  have z : j≠e.1 := fun u => Bool.false_ne_true (a.symm.trans (u ▸ b))
  refine ⟨j,z,d,v,?_⟩
  obtain ⟨l,r⟩ := Capsule.Board.priority a b d s w
  rcases e with ⟨i,_|_⟩
  · exact fun q => l.not_ge q.1
  exact fun q => r.le.not_gt q.2

end
end Twin.Mist

