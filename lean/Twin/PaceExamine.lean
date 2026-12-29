import Twin.PacePreserve

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable {A : Scheme} {n t i j : ℕ}
def askAt (A : Scheme) (t : ℕ) (b : Bool) (i j : ℕ) :=
  start A t+(A.lanes+((if b then square A else 0)+(j+A.lanes*i)))

theorem visit (t : ℕ) (b : Bool) (x : i<A.lanes) (y : j<A.lanes) :
    let n := askAt A t b i j
    first A t≤n ∧ n<start A (t+1) ∧ time A n=t ∧ A.lanes≤phase A n ∧
      (earlier A n ↔ b=true) ∧ row A n=i ∧ col A n=j := by
  have r : j+A.lanes*i<square A := push_lt y x
  let f := (if b then square A else 0)+(j+A.lanes*i)
  have e : A.lanes+f<period A := by
    unfold period f
    split <;> omega
  obtain ⟨p,q⟩ := stamp e t
  let n := start A t+(A.lanes+f)
  have w : offset A n=f := by rw [offset,q,Nat.add_sub_cancel_left]
  have g : earlier A n ↔ b=true := by
    rw [earlier,w]
    cases b <;> simp [f,not_le.mpr r]
  have k : pair A n=j+A.lanes*i := by
    rw [pair,w]
    by_cases l : b=true
    · rw [if_pos (g.mpr l)]
      simp [f,l]
    rw [if_neg (mt g.mp l)]
    simp [f,l]
  refine ⟨?_,?_,p,?_,g,?_,?_⟩
  · dsimp only [askAt,first]
    omega
  · rw [begins]
    exact Nat.add_lt_add_left e _
  · exact q.symm ▸ Nat.le_add_right _ f
  · change row A n=i
    rw [row,k]
    exact tail_push y _
  change col A n=j
  rw [col,k]
  exact head_push y _

variable {a : Memory}
def across (A : Scheme) (a : Memory) (t i j : ℕ) :=
  A.across t i (Fixed.read A a t i) j (Fixed.read A a t j)
def step (A : Scheme) (a : Memory) (t i j : ℕ) :=
  A.step t i (Fixed.read A a t i) j (Fixed.read A a (t+1) j)

theorem samePair (u : Fixed A a) (ht : t≤A.steps)
    (h : first A t≤n) (q : n<start A (t+1))
    (k : ¬earlier A n) (v : row A n<A.lanes) (e : col A n<A.lanes) :
    A.across (time A n) (row A n) (a n (lookup A n)) (col A n) (a n (address A n)) ↔
      across A a t (row A n) (col A n) := by
  have p : start A t≤n := by unfold first at h;omega
  have c := atPhase p q
  have d : ¬phase A n<A.lanes := by unfold first at h;omega
  rw [lookup,address,reading,if_neg d,if_neg d,if_neg k,on p q,
    u.current ht e h q.le,u.current ht v h q.le]
  rfl

theorem nextPair (u : Fixed A a) (ht : t≤A.steps) (m : t≠0)
    (h : first A t≤n) (q : n<start A (t+1))
    (k : earlier A n) (v : row A n<A.lanes) (e : col A n<A.lanes) :
    A.step (time A n-1) (row A n) (a n (lookup A n)) (col A n) (a n (address A n)) ↔
      step A a (t-1) (row A n) (col A n) := by
  have p : start A t≤n := by unfold first at h;omega
  have c := atPhase p q
  have d : ¬phase A n<A.lanes := by unfold first at h;omega
  rw [lookup,address,reading,if_neg d,if_neg d,if_pos k,on p q,
    u.current ht e h q.le,u.prior ht m v p q.le,step,Nat.sub_add_cancel (by omega)]
end Scan

end RAM

end
end Twin.Pace

