import Twin.RaysTags

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

theorem kind_pos (i b) : 1≤kind i b ∧ kind i b≤4 := by
  cases i <;> cases b <;> decide

variable {A B : Capsule.Board} (m : Mirror R A B)
    (k : Clock R u v x y) (a : A.N.Good s n u v) (d : B.N.Good t n x y)

include k a d
theorem tag_order (i j) (b c) :
    (A.print s n).tag (i,b)≤(A.print s n).tag (j,c) ↔
    (B.print t n).tag (m.eqv i,b)≤(B.print t n).tag (m.eqv j,c) := by
  rw [tag,tag,tag,tag,m.lead i,m.lead j]
  have := see m k a d i j b c
  have := see m k a d j i c b
  have := kind_pos (B.lead (m.eqv i)) b
  have := kind_pos (B.lead (m.eqv j)) c
  omega

theorem serial (i b) :
    (A.print s n).raw.atTime (i,b)=(B.print t n).raw.atTime (m.eqv i,b) := by
  let f := Equiv.prodCongr m.eqv (Equiv.refl Bool)
  apply rank (p:=(A.print s n).tag) (q:=(B.print t n).tag) (c:=A.N.num.events)
    (d:=B.N.num.events) f _ _ (i,b)
  · rintro ⟨i,b⟩
    change 2*A.N.num.code i+(if b then 1 else 0) =
        2*B.N.num.code (m.eqv i)+(if b then 1 else 0)
    rw [m.tie]
  rintro ⟨i,b⟩ ⟨j,c⟩
  exact tag_order m k a d i j b c

end Axis

end

end Twin.Rays
