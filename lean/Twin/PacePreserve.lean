import Twin.PaceTick

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable {A : Scheme} {n t i j : ℕ}
variable {a : Memory}
def Fixed (A : Scheme) (a : Memory) :=
  ∀ n, n<(machine A).turns → ∀ i, i<(machine A).words →
    (phase A n<A.lanes → i≠address A n) → a (n+1) i=a n i

theorem stable {r : Reg} (u : (machine A).Run r a) : Fixed A a := by
  intro n h i e g
  by_cases d : i=address A n
  · subst i
    have f : A.lanes ≤ phase A n := le_of_not_gt (fun b => g b rfl)
    exact ((u.live n h).2.2.1.2 f).1
  exact (u.live n h).2.2.2 _ e d

namespace Fixed
variable (b : Fixed A a)
include b

theorem after (ht : t≤A.steps) (hi : i<A.lanes)
    (h : start A t+i<n) (q : n≤start A (t+1)) :
    a n (bank A t i)=a (start A t+i+1) (bank A t i) := by
  change start A t+i+1≤n at h
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    have e := (atPhase (by omega : start A t≤n) q)
    have d (p : phase A n<A.lanes) : bank A t i≠address A n := by
      rw [address,on (by omega : start A t≤n) q,if_pos p]
      rw [Ne,bank_inj]
      omega
    exact (b _ (lt_of_lt_of_le q (order ht)) _ (bank_lt A _ hi) d).trans
      (ih (by omega))

theorem previous (ht : t+1≤A.steps) (hi : i<A.lanes)
    (h : start A (t+1)≤n) (q : n≤start A (t+1+1)) :
    a n (bank A t i)=a (start A (t+1)) (bank A t i) := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    have d (p : phase A n<A.lanes) : bank A t i≠address A n := by
      rw [address,on l q,if_pos p]
      exact distinct _ _ hi p
    exact (b _ (lt_of_lt_of_le q (order ht)) _ (bank_lt A _ hi) d).trans (ih (by omega))

def read (A : Scheme) (a : Memory) (t i : ℕ) := a (start A t+i+1) (bank A t i)
theorem current (ht : t≤A.steps) (hi : i<A.lanes)
    (h : first A t≤n) (q : n≤start A (t+1)) :
    a n (bank A t i)=read A a t i :=
  b.after ht hi (by unfold first at h; omega) q

theorem prior (ht : t≤A.steps) (m : t≠0) (hi : i<A.lanes)
    (h : start A t≤n) (q : n≤start A (t+1)) :
    a n (bank A (t-1) i)=read A a (t-1) i := by
  cases t with
  | zero => contradiction
  | succ t =>
    exact (b.previous ht hi h q).trans (b.current (by omega) hi (span _ _) le_rfl)
end Fixed
end Scan

end RAM

end
end Twin.Pace

