import Twin.RaysJoint

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem Frontier.given (a : Frontier P s L C U V) :
    plan L s C (aim s U V) (gap s) := by
  obtain ⟨g,h,d⟩ := a.available
  rw [gap]
  split
  · exact g
  next e =>
    have : min (min s.ca s.cb) (change s)=s.ca ∨
        min (min s.ca s.cb) (change s)=s.cb ∨
        min (min s.ca s.cb) (change s)=change s := by omega
    rcases this with p|p|p <;> rw [p]
    · exact g
    · exact h
    exact d e

theorem carry (u : Region P s L C U V) (e : Alike s t) (f)
    (a : L.opt s (L.LP C) (aim s U V) f)
    (b : L.opt s (L.forcedLP C) (aim s U V) f) :
    Result P t L C (aim t U V) f := by
  have r := u _ e
  have j := (internal u e _ a.1.1).mp a.2.1
  exact ⟨r.word,⟨a.1,j,r.bound⟩,⟨b.1,j,fun _ g => r.bound _ (Mist.relax r.word g)⟩,
    r.given,r.yes,r.reject⟩

open Capsule.CNF

theorem repriced (G : Source v) (A : Start.Setup s (2*CNF.mass G)) (co : Nat.Coprime s.a s.b)
    (e : Alike s t) :
    Result (∃ x,sat G x) t (Make.path G A) (Make.cap G s) (aim t (Make.U G s) (Make.V G s))
      (fun i => (Make.parts G A i:ℝ)) := by
  have a := Make.result G A co
  rw [Make.bill] at a
  exact carry (region G A co) e _ a.opt a.forced

end Axis

end

end Twin.Rays
