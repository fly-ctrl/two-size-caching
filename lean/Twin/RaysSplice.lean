import Twin.RaysStart

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

namespace Board
variable {v : ℕ} (G : Start.Setup s v) {F : Formula v}

theorem fee (s : Spec) {d} (a : s.size d) : base s*s.a≤s.fee d*s.scale := by
  have h : s.a≤d := by rcases a with rfl|rfl;exact le_rfl;exact s.hab.le
  have m : base s≤s.time d := by unfold base Spec.time;split <;> omega
  rw [mul_comm _ s.scale,s.unit_price a,mul_comm]
  exact Nat.mul_le_mul h m

theorem read (ne : s.x≠s.y) (p)
    (a : (G.file F).Fits p (capacity s v)) (h : Safe s D (width s (repeatAll s F)))
    (e : (G.file F).value s p*s.scale+D=G.height F*s.scale) : signedOff F := by
  let H := repeatAll s F
  let y := p ∘ Sum.inl
  let z : Seam.chosen s H := p ∘ Sum.inr
  have j := G.joint H
  have l := ((G.file F).binary p).mpr a
  have w := j.pull l
  have m := ((body s H).path.binary _).mp w.2
  have b := Nat.mul_le_mul_right s.scale (Rays.bound z m)
  rw [Start.Setup.file,wire,value_add,Start.Setup.height,optimum,add_mul,add_mul] at e
  change G.path.value s y*s.scale+(body s H).path.value s z*s.scale+D=
    G.path.value s (fun _ => true)*s.scale + target s H*s.scale at e
  by_cases g : y=fun _ => true
  · have x := j.meet l
    change back G.path G.cut (G.path.units y)+front (body s H).path (Seam.split s H)
      ((body s H).path.units z)≤_ at x
    rw [g] at x e
    exact force ne z m (by linarith [G.crowded]) h (by rw [add_assoc] at e;exact Nat.add_left_cancel e)
  have x : ∃ i,y i=false := by
    by_contra! f
    exact g (funext fun i => Bool.eq_true_of_not_eq_false (f i))
  obtain ⟨i,j⟩ := x
  have c := Nat.mul_le_mul_right s.scale (G.lose y j)
  rw [add_mul] at c
  have := fee s (G.word.sizes i)
  have l := h.short
  unfold small at l
  omega
end Board

end Border

end

end Twin.Rays
