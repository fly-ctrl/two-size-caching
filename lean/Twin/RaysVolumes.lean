import Twin.RaysPremium

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

def mass (_L : Line I) (g : I → ℝ) := ∑ i,g i
def complete (s : Spec) (U V : ℕ) := U*s.a+V*s.b

def hits (L : Line I) (d : ℕ) (g : I → ℝ) :=
  ∑ i,if L.size i=d then g i/(L.size i:ℝ) else 0

theorem coins (h : L.Word s) (g) :
    L.profit s g = hits L s.a g*s.ca + hits L s.b g*s.cb := by
  rw [Line.profit,hits,hits,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h.sizes i with e|e
  · simp [e,s.hab.ne,div_mul_eq_mul_div]
  simp [e,s.hab.ne',div_mul_eq_mul_div]

theorem equal (h : L.Word s) (g) :
    mass L g = hits L s.a g*s.a + hits L s.b g*s.b := by
  rw [mass,hits,hits,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h.sizes i with e|e
  · simp [e,s.hab.ne,s.ha.ne']
  simp [e,s.hab.ne',s.hb.ne']

def room (L : Line I) (s : Spec) (U V : ℕ) (g) := (complete s U V:ℝ)-mass L g
def count (L : Line I) (s : Spec) (r : Bool) (U V : ℕ) (g) :=
  (high r U V:ℝ) - hits L (high r s.a s.b) g

theorem diff (h : L.Word s) (r U V k m) (g) :
    (aim (premium s r k m) U V:ℝ)-L.profit (premium s r k m) g =
      (m+1:ℕ)*room L s U V g + (k:ℝ)*count L s r U V g := by
  have a : L.Word (premium s r k m) := ⟨h.order,h.bound,h.unique,h.sizes⟩
  rw [coins a,room,equal h]
  cases r <;> simp [aim,count,high,complete] <;> ring

end Axis

end

end Twin.Rays
