import Twin.RaysNatural

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d f

theorem loss (k m) :
    L.value (premium s r k m) p + ((m+1)*E L s U V p+k*K L s r U V p) =
      aim (premium s r k m) U V := by
  have h := (reg s (.self s)).word
  have a : L.Word (premium s r k m) := ⟨h.order,h.bound,h.unique,h.sizes⟩
  have c := real reg d f
  have q := diff h r U V k m (L.units p)
  rw [c.1,c.2,a.binary_profit,sub_eq_iff_eq_add',eq_comm] at q
  exact_mod_cast q

theorem exact (e : Alike s t) :
    minimum s r * L.value t p + (wage t r*E L s U V p+change t*K L s r U V p) =
      minimum s r * aim t U V := by
  have h := (reg t e).word
  have c := real reg d f
  have q := weighted h (sale e d) U V (L.units p)
  have m : minimum s r=minimum t r := by rw [minimum,minimum,e.a,e.b]
  rw [← m,← sameRoom e.a e.b,← sameCount e.a e.b,c.1,c.2,h.binary_profit,mul_sub,
    sub_eq_iff_eq_add',eq_comm] at q
  exact_mod_cast q

end Axis

end

end Twin.Rays
