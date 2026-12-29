import Twin.CapsuleDial

namespace Twin.Capsule
open Finset Row

namespace Board
variable {A : Board} {s : Spec} {w T C : ℕ} {p : A.N.Pick} {d : A.N.Id → ℕ}
    (h : A.N.Good s w 0 T) {f : Bool}

theorem priority {i j : A.N.Id} (a : A.lead i=false) (b : A.lead j=true)
    (e : A.N.job j=A.N.job i) (s w) :
    (A.print s w).raw.l i<(A.print s w).raw.l j ∧
    (A.print s w).raw.r j<(A.print s w).raw.r i := by
  constructor
  · apply Rank.lt _ _ (i:=(i,false)) (j:=(j,false))
    simp [Pier.Views.tag,print,lo,a,b,e]
  apply Rank.lt _ _ (i:=(j,true)) (j:=(i,true))
  simp [Pier.Views.tag,print,hi,a,b,e]

theorem loan (q : Stored A C p d) {t : Fin (word h).input.len} {i : A.N.Id}
    (a : (word h).input.needs f ((A.print s w).raw.retain p) t i) :
    ∃ j, p j=true ∧ A.N.job j=A.N.job i ∧ d j=d i ∧
        (j=i ∨ i=(word h).input.req t ∧ ¬ (A.print s w).raw.covers j t.val) := by
  cases k : p i
  · obtain ⟨m,j,e,v,r,l⟩ := q.use i k
    have u := ((word h).served a).2.resolve_left (by simp [k])
    obtain ⟨x,y⟩ := priority m e r s w
    exact ⟨j,v,r,l,.inr ⟨((word h).twice t i|>.mpr u.2).symm,
      by unfold Line.covers;omega⟩⟩
  exact ⟨i,k,rfl,rfl,.inl rfl⟩

theorem places (q : Stored A C p d) (f : Bool) :
    (word h).input.Places f ((A.print s w).raw.retain p) C d := by
  refine ⟨fun _ i _ => q.cell i,?_⟩
  intro t i j ne x y
  obtain ⟨r,g,k,m,u⟩ := loan h q x
  obtain ⟨l,b,a,z,c⟩ := loan h q y
  have ixt := ((word h).served x).1
  have jxt := ((word h).served y).1
  have rl : r≠l := by
    intro e
    subst l
    rcases u with u|u <;> rcases c with c|c
    · exact ne (u.symm.trans c)
    · exact c.2 (u.symm ▸ ixt)
    · exact u.2 (c.symm ▸ jxt)
    exact ne (u.1.trans c.1.symm)
  have e := q.free r l rl g b
  rw [k,a,m,z] at e
  rcases e with e|e|e
  · exact e
  · exact ((pack_before h e).not_ge (Line.shared (word h) jxt ixt).le).elim
  exact ((pack_before h e).not_ge (Line.shared (word h) ixt jxt).le).elim
end Board

end Twin.Capsule

