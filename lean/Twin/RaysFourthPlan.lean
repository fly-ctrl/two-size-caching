import Twin.RaysFourthPrice

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Mix
variable {V W : Row n} {M : Finset (Fin n)} {i j : Fin n}
    (z : Switch s M V W i j) (t : ℕ)

variable (h : Half s V M i j) (c : banded s C V)

include z h c in
theorem arrange (co : Nat.Coprime s.a s.b) (d : banded s C W) (x : D+s.ca=change s+s.cb) :
    Carry (Mix.block s M) C V W D := by
  intro u
  refine ⟨Switch.play s M V W (hole s j) u,home s M V W j u,
    ⟨homes z u h c d,?_,?_⟩,value z u h c co d x⟩
  · rintro ((k|k)|k) _ l
    · exact (reserved u h c k).2
    · exact ((interior s M u k.1).1.ne' l).elim
    exact (window2 h).2.trans (increasing _ (Nat.succ_le_succ j.isLt.le))
  rintro ((k|k)|k) _ l
  · change Mix.mid s M u k.1=u+(s.x+s.y) at l
    rw [← add_assoc] at l
    exact ((interior s M u k.1).2.ne l).elim
  · exact ((last_supply d M u).window (V:=W) (fun _ => le_rfl) k).1
  change u+s.x=u+(s.x+s.y) at l
  have := s.hy
  omega

variable {v : ℕ} {x y : Bits v} {U : Panel v} {g : Triple v}
theorem firstRun (co : Nat.Coprime s.a s.b) (q : s.y<s.x) (r : Swap.Flip x y (g 0))
    (a : Capsule.advance true U (grid s x 1)) (m : D+s.ca=change s+s.cb) :
    Carry (test s false true g 0) (capacity s v) U (grid s y 1) D := by
  have f := grid_ok s x 1
  have w := grid_ok s y 1
  have z := r.flow (s:=s) (p:=1) (σ:=false) q
  have e : Half s (grid s x 1) {side (g 0) false,tag v 0}
      (side (g 0) false) (side (g 0) true) := by
    refine ⟨by simp,?_,z.left,z.right,z.va,z.vb,?_⟩
    · simp only [mem_insert,mem_singleton]
      have := z.left;have := z.right
      have := side_lt (g 0) true 0
      omega
    intro u a
    rcases mem_insert.mp a with rfl|b
    · exact z.va
    rw [mem_singleton.mp b,grid,weight_tag,if_neg (by decide),one_mul]
  have j := free (wash_plan f a (s.h-1))
  have k := free (spread w (.refl _) false)
  have p := j.seq ((arrange z e f co w m).seq k)
  rw [zero_add,add_zero] at p
  exact p

end Border

end

end Twin.Rays
