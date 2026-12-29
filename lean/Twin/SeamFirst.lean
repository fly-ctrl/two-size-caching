import Twin.SeamPoint

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Twin.Mist
variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}
open Pier

abbrev unitNet (s : Spec) (F : Formula v) := ((body s F).out 0).N
def feed (s : Spec) (F : Formula v) := ((body s F).out 0).print s (Cols v+3)
def split (s : Spec) (F : Formula v) := (feed s F).cut 9

theorem readable (s : Spec) (F : Formula v) :
    (unitNet s F).Good s (Cols v+3) 0 (body s F).duration := by
  have r := (body s F).good 0
  rw [zero_add] at r
  exact r

theorem before (i : (unitNet s F).Id) :
    (body s F).path.l i < split s F ↔
    ((unitNet s F).job i).l=0 ∧ ((unitNet s F).job i).i≤1 := by
  change (feed s F).raw.atTime (i,false) < (feed s F).cut 9 ↔ _
  rw [Views.position]
  have b := Capsule.Board.radix_le (k:=((unitNet s F).job i).l) (q:=0)
    ((readable s F).cols i).1 (show 1≤Cols v+3 by omega)
  rw [zero_mul,zero_add] at b
  simp only [Views.tag,feed,Capsule.Board.print,Capsule.Board.lo,Bool.false_eq_true,↓reduceIte]
  unfold unitNet at *
  split <;> omega

theorem later (i : (unitNet s F).Id) : split s F ≤ (body s F).path.r i := by
  apply le_of_not_gt
  change ¬(feed s F).raw.atTime (i,true) < (feed s F).cut 9
  rw [Views.position]
  have b : 1 < ((body s F).out 0).hi (Cols v+3) i := by
    have a : 0 < ((unitNet s F).job i).r := lt_of_le_of_lt (Nat.zero_le _)
      ((readable s F).bounds i).2.1
    simpa only [unitNet,Capsule.Board.hi,zero_mul,zero_add] using
      (Rank.radix (b:=((unitNet s F).job i).j) a (show 1<Cols v+3+1 by omega))
  simp only [Views.tag,feed,Capsule.Board.print,↓reduceIte]
  split <;> omega

theorem narrow {e : (unitNet s F).Id × Bool}
    (g : (body s F).path.atTime e<split s F) :
    checkpoint ((body s F).out 0) (Cols v+3) e≤1 := by
  rcases e with ⟨i,b⟩
  cases b
  · have h := (before (s:=s) (F:=F) i).mp g
    simp only [checkpoint,Bool.false_eq_true,↓reduceIte,Capsule.Board.lo]
    unfold unitNet at h
    rw [h.1,zero_mul,zero_add]
    exact h.2
  exact ((later i).not_gt g).elim

end
end Twin.Seam
