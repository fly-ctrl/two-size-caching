import Twin.RelayBounds

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

open Counter

def values (x : Counter.Input) := blockAt ((decode x.data).C+1) x.guess
def confirm (s : Spec) (b : Bool) (x : Counter.Input) :=
  let F := decode x.data
  F.code=x.data ∧ F.full s ∧ F.W.Twice s ∧ inspect F s b (values x)

theorem checkable (s : Spec) (b : Bool) : Fast oracle (confirm s b) := by
  have g := read_bits ordinary
  have v : Lookup oracle values := by
    intro T V p h i e
    have k := (h g.cap).succ
    unfold values blockAt sumTo
    apply k.collect
    intro T' V' q y j u
    exact Counter.guess (h.thenView y) (u.add (y (k.mul e)))
  exact (g.code.equal ordinary).and ((g.full s).and ((g.typed s).and (v.inspect g s b)))

theorem guess_iff (s : Spec) (b : Bool) (x : Data) :
    storage s b x ↔ ∃ g,confirm s b ⟨x,g⟩ := by
  constructor
  · rintro ⟨c,u,y,h,q⟩
    obtain ⟨w,p,v⟩ := (verify h).mp q
    obtain ⟨g,rfl⟩ := gather p
    exact ⟨g,c,u,y,v⟩
  rintro ⟨g,c,u,y,v⟩
  obtain ⟨h,t⟩ := y
  exact ⟨c,u,⟨h,t⟩,h,(verify h).mpr ⟨_,blockAt_le _ _,v⟩⟩

theorem accepts {A : Language} {P : Counter.Input → Prop} (a : Fast oracle P)
    (q : ∀ x,A x ↔ ∃ g,P ⟨x,g⟩) : TM.NP A := by
  obtain ⟨t,r⟩ := a
  have v (x) : A x ↔ ∃ g,t.val (oracle ⟨x,g⟩)=0 := by
    rw [q]
    exact exists_congr fun _ => (r _).symm
  obtain ⟨c,p,f⟩ := decideRun t
  let z := reach t * Bound.fixed 2 + Bound.fixed 3 + Counter.cost p
  obtain ⟨d,h⟩ := z.power
  refine ⟨Counter.machine c true,d,fun x => ⟨fun u => ?_,sound f v⟩⟩
  obtain ⟨g,e⟩ := (v x).mp u
  apply TM.padded _ _ _ _ (h x.length)
  exact Counter.accept (p:=p) (f ⟨x,clip g ((reach t).eval x.length)⟩)
    (by rw [Store.get,← clip_val,e])

end
end Twin.Relay

