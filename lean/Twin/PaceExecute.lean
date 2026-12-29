import Twin.PaceRecover

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable {A : Scheme} {n t i j : ℕ}
def state (z : A.Form) : Memory
  | 0 => fun _ => 0
  | n+1 => fun i => if h : phase A n<A.lanes then
      if i=address A n then z (time A n) ⟨_,h⟩ else state z n i
    else state z n i

theorem written (z : A.Form) (h : phase A n < A.lanes) :
    state z (n+1) (address A n)=z (time A n) ⟨_,h⟩ := by
  simp only [state,dif_pos h,↓reduceIte]

theorem keeps (z : A.Form) : Fixed A (state z) := by
  intro n _ i _ e
  rw [state]
  dsimp only
  split
  next h => rw [if_neg (e h)]
  rfl

theorem stored (z : A.Form) (t : ℕ) (h : i<A.lanes) :
    Fixed.read A (state z) t i=z t ⟨_,h⟩ := by
  obtain ⟨u,v,w⟩ := issue t h
  rw [Fixed.read,←w,written z (v.symm ▸ h),u]
  exact congrArg (z t) (Fin.ext v)

variable {z : A.Form}
theorem small (l : 0<A.lanes) (a : A.Valid z) (h : n≤(machine A).turns)
    (i : ℕ) : state z n i<A.labels+1 := by
  induction n with
  | zero => rw [state];exact Nat.succ_pos _
  | succ n ih =>
    rw [state]
    dsimp only
    split
    next u =>
      split
      · exact Nat.lt_succ_of_lt (a.1 _ (date l h) _).1
      exact ih (by omega)
    exact ih (by omega)

theorem gate_ok (l : 0<A.lanes) (a : A.Valid z) (h : n<(machine A).turns) :
    gate A n (state z n (address A n)) (state z n (lookup A n))
      (state z (n+1) (address A n)) := by
  have ht := date l h
  obtain ⟨p,q⟩ := inside l n
  obtain ⟨v,e⟩ := indices l n
  constructor
  · intro m
    rw [written z m]
    exact a.1 _ ht _
  intro m
  have g : first A (time A n) ≤ n := (Nat.add_le_add_left m _).trans_eq (division n)
  refine ⟨?_,?_,?_⟩
  · simp only [state,dif_neg (not_lt.mpr m)]
  · intro b d
    rw [samePair (keeps z) ht g q b v e,across,stored z _ v,stored z _ e]
    exact a.2.1 _ ht ⟨_,v⟩ ⟨_,e⟩ (fun k => d (congrArg Fin.val k))
  intro b d
  rw [nextPair (keeps z) ht d g q b v e,step,stored z _ v,stored z _ e]
  exact a.2.2 (time A n-1) (by omega) ⟨_,v⟩ ⟨_,e⟩

theorem execute (l : 0<A.lanes) (a : A.Valid z) : (machine A).yes := by
  refine ⟨fun _ => 0,state z,⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro n hn
    exact ⟨Nat.succ_pos _,fun i _ => small l a hn i⟩
  intro n h
  have e := locations l n
  exact ⟨e.1,e.2,gate_ok l a h,fun _ u d => keeps z n h _ u (fun _ => d)⟩

theorem correct (l : 0<A.lanes) : A.yes ↔ (machine A).yes :=
  ⟨fun ⟨_,b⟩ => execute l b,accepted⟩
end Scan

end RAM

end
end Twin.Pace
