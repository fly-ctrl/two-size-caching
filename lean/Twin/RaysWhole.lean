import Twin.RaysToll

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

def file (F : Formula v) := wire G.path G.cut s (repeatAll s F)
def height (F : Formula v) := optimum G.path s (fun _ => true) (repeatAll s F)
def point (F : Formula v) :=
  Sum.elim (G.path.units (fun _ => true)) (vector s (repeatAll s F))

theorem proper (F : Formula v) : (G.file F).Word s :=
  (G.joint _).word

theorem cap (p : Ix s v → Bool) :
    G.path.value s p ≤ G.path.value s (fun _ => true) := by
  apply Finset.sum_le_sum
  intro i _
  cases p i <;> simp

theorem force (co : Nat.Coprime s.a s.b) (F : Formula v) (p)
    (a : (G.file F).Fits p (capacity s v)) :
    (G.file F).value s p ≤ G.height F ∧
      ((G.file F).value s p + gap s ≤ G.height F ∨ signedOff F) := by
  let H := repeatAll s F
  let y := p ∘ Sum.inl
  let z : Seam.chosen s H := p ∘ Sum.inr
  have j := G.joint H
  have l := ((G.file F).binary p).mpr a
  have w := j.pull l
  have m := ((body s H).path.binary _).mp w.2
  have b := Rays.bound z m
  have c := G.cap y
  rw [file,wire,value_add,height,optimum]
  change G.path.value s y + (body s H).path.value s z ≤ G.path.value s (fun _ => true) +
    target s H ∧ (G.path.value s y + (body s H).path.value s z + gap s ≤
      G.path.value s (fun _ => true) + target s H ∨ _)
  refine ⟨Nat.add_le_add c b,?_⟩
  by_cases g : y=fun _ => true
  · by_cases r : (body s H).path.value s z+gap s≤target s H
    · exact .inl (by omega)
    right
    have x := j.meet l
    change back G.path G.cut (G.path.units y)+front (body s H).path (Seam.split s H)
      ((body s H).path.units z)≤_ at x
    rw [g] at x
    exact read_path co z m (by linarith [G.crowded]) (lt_of_not_ge r)
  have x : ∃ i,y i=false := by
    by_contra! f
    exact g (funext fun i => Bool.eq_true_of_not_eq_false (f i))
  obtain ⟨i,e⟩ := x
  have := G.lose y e
  have := G.positivity i
  exact .inl (by omega)


end Start.Setup

end

end Twin.Rays
