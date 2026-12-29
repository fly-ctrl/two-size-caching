import Twin.PaceMemory

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Device
variable {m : Device} {r : Reg} {a : Memory}
theorem Run.pair (u : m.Run r a) (t : ℕ) (h : t≤m.turns) :
    (m.report r a t 0).used<m.limit := by
  simp only [report]
  split
  next v => exact (u.sane _ h).2 _ (u.live t v).2.1
  exact (u.sane _ h).1

theorem Run.lift (u : m.Run r a) : m.schema.yes := by
  let z : m.schema.Form := fun t i => Card.pack m.limit (m.report r a t i.val)
  have get (t : ℕ) (h : t≤m.turns) (i : Fin m.schema.lanes) :
      Card.parse m.limit (z t i)=m.report r a t i.val :=
    Card.exactness (u.sane _ h).1 (u.pair _ h)
  refine ⟨z,?_,?_,?_⟩
  · intro t ht i
    obtain ⟨b,w⟩ := u.sane t ht
    have v : (m.report r a t i.val).used<m.limit := u.pair t ht
    have y : (m.report r a t i.val).total<m.limit := w _ i.isLt
    refine ⟨Card.small (a:=m.report r a t i.val) b v y,?_⟩
    change m.token t i.val (Card.parse _ _)
    rw [get _ ht]
    refine ⟨b,v,y,?_,?_⟩
    · rintro rfl
      exact ⟨u.start.1,u.start.2 _ i.isLt⟩
    intro e
    have k := u.live t e
    refine ⟨k.1,k.2.1,?_⟩
    simp only [report,if_pos e]
    intro g
    rw [g]
  · intro t ht i j _
    change (Card.parse m.limit (z t i)).name=(Card.parse m.limit (z t j)).name ∧
      (Card.parse m.limit (z t i)).used=(Card.parse m.limit (z t j)).used
    rw [get _ ht,get _ ht]
    exact ⟨rfl,rfl⟩
  intro t ht i j k
  have e : i=j := Fin.ext k
  subst j
  change m.compare t i.val (Card.parse _ _) (Card.parse _ _)
  rw [get _ ht.le,get _ ht]
  have h : t<m.turns := ht
  simp only [compare,report,if_pos h]
  constructor
  · intro d
    rw [d]
    exact (u.live t h).2.2.1
  exact (u.live t h).2.2.2 i.val i.isLt
end Device

end RAM

end
end Twin.Pace

