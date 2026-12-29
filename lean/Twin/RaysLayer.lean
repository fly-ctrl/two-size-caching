import Twin.RaysSame

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

open Start Setup
namespace Alike
variable (e : Alike s t) (A : Start.Setup s v)

def front (e : Alike s t) (A : Start.Setup s v) : Start.Setup t v :=
  ⟨A.i,A.j,by
    have h := A.tier
    have := h.sum
    have := h.cost
    have := h.first
    have l : Gap.gapUnit s=Gap.gapUnit t := congrArg₂ Nat.gcd e.a e.b
    refine ⟨?_,?_,?_⟩ <;> simp only [← e.a,← e.b,← e.basic,← l] <;> assumption⟩

include e
theorem numEq : num s v=num t v := by rw [num,num,big,big,e.m,e.h]

theorem cutEq : A.cut=(e.front A).cut := by
  simp only [cut,front,e.numEq]

def sameFront : Same A.path (e.front A).path := by
  have a : 2*s.m=2*t.m := by rw [e.m]
  have b : big s v=big t v := by rw [big,big,e.h]
  refine ⟨Equiv.sumCongr (finCongr a) (finCongr b),?_,?_⟩
  · rintro (i|i) c <;> cases c <;>
      simp [Setup.path,release,enter,front,cut,e.numEq,e.m,b] <;> rfl
  rintro (i|i) <;> simp [Setup.path,e.a,e.b]

theorem word (F : Formula v) : Nonempty (Same (A.file F) ((e.front A).file F)) := by
  have p : repeatAll s F=repeatAll t F := by simp only [repeatAll,copies,e.a]
  rw [file,file,p,wire,wire]
  obtain ⟨⟨g⟩,c⟩ := common e (repeatAll t F)
  exact ⟨(e.sameFront A).append g (e.cutEq A) c⟩
end Alike

end Axis

end

end Twin.Rays
