import Twin.PaceMemoryLift

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Device
variable {m : Device}

theorem lower (h : 0<m.words) (u : m.schema.yes) : m.yes := by
  obtain ⟨z,b,d,l⟩ := u
  let zero : Fin m.schema.lanes := ⟨0,h⟩
  let c (t i : ℕ) := Card.parse m.limit (z t (if v : i<m.words then ⟨i,v⟩ else zero))
  have read (t i : ℕ) (e : i<m.words) :
      c t i=Card.parse m.limit (z t ⟨i,e⟩) := by unfold c;rw [dif_pos e]
  let r : Reg := fun t => (c t 0).name
  let a : Memory := fun t i => (c t i).total
  have localOK (t : ℕ) (ht : t≤m.turns) (i : ℕ) (p : i<m.words) : m.token t i (c t i) := by
    rw [read _ _ p]
    exact (b _ ht ⟨i,p⟩).2
  have same (t : ℕ) (ht : t≤m.turns) (i : ℕ) (p : i<m.words) :
      (c t i).name=r t ∧ (c t i).used=(c t 0).used := by
    by_cases e : i=0
    · subst i
      exact ⟨rfl,rfl⟩
    unfold r
    rw [read _ _ p,read _ _ h]
    exact d t ht ⟨i,p⟩ zero (fun j => e (congrArg Fin.val j))
  refine ⟨r,a,⟨((localOK _ (Nat.zero_le _) _ h).2.2.2.1 rfl).1,
    fun _ e => ((localOK _ (Nat.zero_le _) _ e).2.2.2.1 rfl).2⟩,
    fun _ ht => ⟨(localOK _ ht _ h).1,fun _ e => (localOK _ ht _ e).2.2.1⟩,?_⟩
  intro t ht
  have trans (i : ℕ) (e : i<m.words) : m.compare t i (c t i) (c (t+1) i) := by
    rw [read _ _ e,read _ _ e]
    exact l _ ht ⟨i,e⟩ ⟨i,e⟩ rfl
  obtain ⟨x,y,_⟩ := (localOK t ht.le _ h).2.2.2.2 ht
  let i := m.addr t (r t)
  let j := m.peer t (r t)
  have ix : i<m.words := x
  have jy : j<m.words := y
  have ai := same t ht.le _ ix
  have bj := same t ht.le _ jy
  have p := ((localOK t ht.le _ jy).2.2.2.2 ht).2.2
  have q : (c t i).used=a t j := ai.2.trans
    (bj.2.symm.trans (p (by rw [bj.1])).symm)
  refine ⟨x,y,?_,?_⟩
  · have e := (trans i ix).1 (by rw [ai.1])
    rw [ai.1,q,(same (t+1) ht i ix).1] at e
    exact e
  intro k ek d
  apply (trans k ek).2
  rw [(same _ ht.le k ek).1]
  exact d

theorem exactness (h : 0<m.words) : m.yes ↔ m.schema.yes := by
  exact ⟨fun ⟨_,_,u⟩ => u.lift,lower h⟩
end Device

end RAM

end
end Twin.Pace

