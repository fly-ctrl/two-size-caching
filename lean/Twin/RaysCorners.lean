import Twin.RaysWeights
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem unbounded {p q : ℝ} (a : ∀ n : ℕ,0≤(n+1:ℕ)*p+q) : 0≤p := by
  by_contra! l
  have h := neg_pos.mpr l
  obtain ⟨m,w⟩ := exists_nat_gt (q/(-p))
  have k := (div_lt_iff₀ h).mp w
  have f := a m
  rw [Nat.cast_add,Nat.cast_one] at f
  linarith

theorem both (u : Region P s L C U V) (d : pays s r) (g) (z : L.LP C g) :
    0≤room L s U V g ∧ 0≤count L s r U V g := by
  have h := (u s (.self s)).word
  have f (k m : ℕ) (v : 0<k) := sub_nonneg.mpr ((u _ (pay_side d v m)).bound g z)
  constructor
  · apply unbounded (q:=count L s r U V g)
    intro n
    have a := f 1 n (by decide)
    rw [diff h,Nat.cast_one,one_mul] at a
    exact a
  apply unbounded (q:=room L s U V g)
  intro n
  have a := f (n+1) 0 (by omega)
  rw [diff h,zero_add,Nat.cast_one,one_mul,add_comm] at a
  exact a

theorem tight (u : Region P s L C U V) (d : pays s r)
    {g} (z : L.LP C g) :
    L.profit s g=aim s U V ↔ room L s U V g=0 ∧ count L s r U V g=0 := by
  have h := (u s (.self s)).word
  have a := both u d g z
  have w := weighted h d U V g
  have b : 0<(wage s r:ℝ) := Nat.cast_pos.mpr (low_positive _ _ s.hca s.hcb _)
  have c : 0<(change s:ℝ) := Nat.cast_pos.mpr (by have := d.ne;unfold change;omega)
  have k : 0<(minimum s r:ℝ) := Nat.cast_pos.mpr (low_positive _ _ s.ha s.hb _)
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at w
    have x := mul_nonneg b.le a.1
    have y := mul_nonneg c.le a.2
    have j := le_antisymm ((le_add_of_nonneg_right y).trans_eq w.symm) x
    have l := le_antisymm ((le_add_of_nonneg_left x).trans_eq w.symm) y
    exact ⟨(mul_eq_zero.mp j).resolve_left b.ne',(mul_eq_zero.mp l).resolve_left c.ne'⟩
  rintro ⟨p,q⟩
  rw [p,q,mul_zero,mul_zero,zero_add] at w
  exact (sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left k.ne')).symm

end Axis

end

end Twin.Rays
