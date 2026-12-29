import Twin.PaceExamine

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable {A : Scheme} {n t i j : ℕ}
variable {a : Memory} {r : Reg}
theorem sample (u : (machine A).Run r a) (h : n<(machine A).turns) :
    gate A n (a n (address A n)) (a n (lookup A n)) (a (n+1) (address A n)) :=
  (u.live n h).2.2.1

theorem single (u : (machine A).Run r a) (ht : t≤A.steps) (hi : i<A.lanes) :
    Fixed.read A a t i<A.labels ∧ A.localTest t i (Fixed.read A a t i) := by
  obtain ⟨p,q,v⟩ := issue t hi
  have h : start A t+i < first A t := Nat.add_lt_add_left hi _
  have b := (sample u (h.trans_le ((span _ _).trans (order ht)))).1 (q.symm ▸ hi)
  rw [p,q,v] at b
  exact b

theorem horizontal (u : (machine A).Run r a) (ht : t≤A.steps)
    (hi : i<A.lanes) (hj : j<A.lanes) (e : i≠j) : across A a t i j := by
  obtain ⟨p,q,_,l,g,v,w⟩ := visit t false hi hj
  have h := (sample u (q.trans_le (order ht))).2 l
  have k := mt g.mp Bool.false_ne_true
  have d := (samePair (stable u) ht p q k (v.symm ▸ hi) (w.symm ▸ hj)).mp
    (h.2.1 k (by rw [v,w];exact e))
  rwa [v,w] at d

theorem vertical (u : (machine A).Run r a) (ht : t<A.steps)
    (hi : i<A.lanes) (hj : j<A.lanes) : step A a t i j := by
  obtain ⟨p,q,d,l,g,v,w⟩ := visit (t+1) true hi hj
  have h := (sample u (q.trans_le (order ht))).2 l
  have k := g.mpr rfl
  have b := (nextPair (stable u) ht (by omega) p q k (v.symm ▸ hi) (w.symm ▸ hj)).mp
    (h.2.2 k (by omega))
  rw [v,w] at b
  exact b

theorem accepted (e : (machine A).yes) : A.yes := by
  obtain ⟨r,a,u⟩ := e
  exact ⟨fun t i => Fixed.read A a t i.val,fun _ ht i => single u ht i.isLt,
    fun _ ht i j e => horizontal u ht i.isLt j.isLt (fun k => e (Fin.ext k)),
    fun _ ht i j => vertical u ht i.isLt j.isLt⟩
end Scan

end RAM

end
end Twin.Pace

