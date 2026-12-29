import Twin.RaysCorners

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem perBound (h : L.Word s) (d : s.x=s.y) (U V) (g) :
    L.profit s g ≤ aim s U V ↔ 0≤room L s U V g := by
  have x : 0<(s.a:ℝ) := Nat.cast_pos.mpr s.ha
  have y : 0<(s.ca:ℝ) := Nat.cast_pos.mpr s.hca
  rw [← sub_nonneg,← mul_nonneg_iff_of_pos_left x,perByte h d, mul_nonneg_iff_of_pos_left y]

theorem perTight (h : L.Word s) (d : s.x=s.y) (U V) (g) :
    L.profit s g=aim s U V ↔ room L s U V g=0 := by
  have x : 0<(s.a:ℝ) := Nat.cast_pos.mpr s.ha
  have y : 0<(s.ca:ℝ) := Nat.cast_pos.mpr s.hca
  rw [eq_comm,← sub_eq_zero,← mul_eq_zero_iff_left x.ne',perByte h d, mul_eq_zero_iff_left y.ne']

theorem sameRoom (a : s.a=t.a) (b : s.b=t.b) (L : Line I) (U V g) :
    room L s U V g=room L t U V g := by simp only [room,complete,a,b]

theorem sameCount (a : s.a=t.a) (b : s.b=t.b) (L : Line I) (r U V g) :
    count L s r U V g=count L t r U V g := by simp only [count,a,b]

theorem internal (u : Region P s L C U V) (e : Alike s t) (g) (z : L.LP C g) :
    L.profit s g=aim s U V ↔ L.profit t g=aim t U V := by
  have j : Region P t L C U V :=
    fun x p => u x ⟨e.a.trans p.a,e.b.trans p.b,e.ab.trans p.ab,e.ba.trans p.ba⟩
  have b (r) (d : pays s r) : L.profit s g=aim s U V ↔ L.profit t g=aim t U V := by
    rw [tight u d z,tight j (sale e d) z,sameRoom e.a e.b,sameCount e.a e.b]
  rcases lt_trichotomy s.x s.y with a|a|a
  · exact b false a
  · have l : t.x=t.y := le_antisymm (e.ab.mp a.le) (e.ba.mp a.ge)
    rw [perTight (u s (.self s)).word a,perTight (u t e).word l,sameRoom e.a e.b]
  exact b true a

end Axis

end

end Twin.Rays
