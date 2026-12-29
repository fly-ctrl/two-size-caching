import Twin.PaceTrace

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

namespace Seed
variable (x : Seed)
def codeBox (a : Box) := push (x.data.length+1) a.info.ip
  (push x.K a.info.port.tile (push x.cap a.info.port.key (push x.cap a.data a.info.state)))
def tail₁ (z : ℕ) := z/(x.data.length+1)
def tail₂ (z : ℕ) := x.tail₁ z/x.K
def tail₃ (z : ℕ) := x.tail₂ z/x.cap
def getBox (z : ℕ) : Box :=
  ⟨⟨x.tail₃ z/x.cap,z%(x.data.length+1),x.tail₁ z%x.K,x.tail₂ z%x.cap⟩,x.tail₃ z%x.cap⟩
def count (M : Machine) := (x.data.length+1)*(x.K*(x.cap*(x.cap*M.limit)))

theorem get_record {c : Config} (p : x.room c) (i : ℕ) :
    x.getBox (x.codeBox (record x c i))=record x c i := by
  have a : c.ip<x.data.length+1 := Nat.lt_succ_of_le p.1
  have b := x.g_lt.mpr p.2
  have k := x.mask_lt c.work
  have y := x.fits c.mem i
  simp only [getBox,tail₁,tail₂,tail₃,codeBox,record,header,port,
    head_push a,tail_push a,head_push b,tail_push b,
    head_push k,tail_push k,head_push y,tail_push y]

theorem digit_lt {M : Machine} {c : Config} (p : x.room c)
    (u : c.state<M.limit) (i : ℕ) : x.codeBox (record x c i)<x.count M :=
  push_lt (Nat.lt_succ_of_le p.1)
    (push_lt (x.g_lt.mpr p.2) (push_lt (x.mask_lt _) (push_lt (x.fits _ _) u)))
end Seed

namespace Machine
variable (M : Machine) (x : Seed)
def tableau : Scheme where
  lanes := x.K
  labels := x.count M
  steps := x.T
  localTest t _ z := M.single x t (x.getBox z)
  across _ _ z _ y := (x.getBox z).info=(x.getBox y).info
  step _ i z j y := i=j → M.link x i (x.getBox z) (x.getBox y)

theorem witness (u : M.success x) : (M.tableau x).yes := by
  obtain ⟨e,a⟩ := M.wait x u
  have m := verify a
  let z : (M.tableau x).Form := fun t i => x.codeBox (record x (e t) i.val)
  have f (t : ℕ) (h : t≤x.T) (i : Fin (M.tableau x).lanes) :
      x.getBox (z t i)=panels x e t i := x.get_record (room a h) i.val
  refine ⟨z,?_,?_,?_⟩
  · intro t h i
    refine ⟨x.digit_lt (room a h) (state_lt a h) i.val,?_⟩
    change M.single x t (x.getBox (z t i))
    rw [f _ h]
    exact m.1 t h i
  · intro t h i j _
    change (x.getBox (z t i)).info=(x.getBox (z t j)).info
    rw [f _ h,f _ h]
    exact m.2.1 t h i j
  intro t h i j k
  have d : i=j := Fin.ext k
  subst j
  change M.link x i.val (x.getBox (z t i)) (x.getBox (z (t+1) i))
  rw [f _ h.le,f _ h]
  exact m.2.2 t h i

theorem reads (u : (M.tableau x).yes) : M.success x := by
  obtain ⟨z,a,b,c⟩ := u
  apply finish (e:=fun t i => x.getBox (z t i))
  refine ⟨fun t h i => (a t h i).2,?_,fun t h i => c t h i i rfl⟩
  intro t h i j
  by_cases g : i=j
  · subst j
    rfl
  exact b t h i j g

theorem correct : M.success x ↔ (M.tableau x).yes := ⟨M.witness x,M.reads x⟩
end Machine

end Desk

end
end Twin.Pace
