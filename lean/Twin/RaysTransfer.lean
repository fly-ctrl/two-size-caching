import Twin.RaysReady

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

theorem transfer (co : Nat.Coprime s.a s.b) (ne : s.x≠s.y) {F : Formula v}
    (l : begins (repeatAll s F)) (k : Swap.extra (repeatAll s F))
    (u : ∃ y,(repeatAll s F).sat y ∧ Swap.on y) :
    plan (G.file F) s (capacity s v) (G.height F) (change s) := by
  obtain ⟨y,w,t⟩ := u
  obtain ⟨x,o,z⟩ := Swap.inside co ne l k w t
  obtain ⟨p,a,r,b⟩ := z 0
  rw [zero_add] at r
  rw [term] at b
  have e : (body s (repeatAll s F)).path.value s p+change s=target s (repeatAll s F) :=
    Nat.eq_of_mul_eq_mul_right s.scale_pos b
  have d := from_house ((body s _).good 0) r.toStored
  obtain ⟨_,h,f⟩ := G.red
  have m := (G.joint _).physical h d _ f (fun i j =>
    (small_home r i j).trans (((first_limit s x l).2 o).le.trans (Nat.le_add_right _ _)))
  refine ⟨_,_,m,?_⟩
  rw [file,wire,value_add,height,optimum]
  exact (add_assoc _ _ _).trans (congrArg _ e)

theorem complete (co : Nat.Coprime s.a s.b) {F : Formula v}
    (l : begins (repeatAll s F)) (k : Swap.extra (repeatAll s F))
    (u : ∃ y,(repeatAll s F).sat y ∧ Swap.on y) :
    plan (G.file F) s (capacity s v) (G.height F) (gap s) := by
  have w : ∃ y,(repeatAll s F).sat y := u.imp fun _ h => h.1
  have a := G.alternatives F l w true
  have b := G.alternatives F l w false
  rw [gap]
  split
  · exact a
  next e =>
    rcases le_total (min s.ca s.cb) (change s) with h|h
    · rw [min_eq_left h]
      rcases le_total s.ca s.cb with t|t
      · rw [min_eq_left t];exact a
      rw [min_eq_right t];exact b
    rw [min_eq_right h]
    exact G.transfer co e l k u

end Start.Setup

end

end Twin.Rays
