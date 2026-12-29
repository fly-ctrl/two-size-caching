import Twin.RaysRecover

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem residue (h : L.Word s) {p}
    (g : volume L p≤complete s U V) (a : number L s.a p≤U)
    {d} (k : s.b∣K L s true U V p+d) : s.b∣E L s U V p+s.a*d := by
  have i := Nat.sub_add_cancel g
  have j : K L s true U V p+number L s.a p=U := Nat.sub_add_cancel a
  change E L s U V p+volume L p=complete s U V at i
  have r := congrArg (· * s.a) j
  rw [add_mul] at r
  rw [volume_eq h,complete,complete] at i
  have b := dvd_mul_of_dvd_left k s.a
  rw [add_mul] at b
  have l := dvd_add b (dvd_mul_left s.b V)
  rw [show K L s true U V p*s.a+d*s.a+V*s.b=
    E L s U V p+s.a*d+number L s.b p*s.b by rw [mul_comm d];omega] at l
  exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp l

def frontier (s : Spec) (r : Bool) (e k : ℕ) :=
  if r then s.b≤e ∨ s.a≤e ∧ 1≤k ∨ s.b≤k ∨
    s.b<2*s.a ∧ s.b-s.a≤e ∧ s.b-1≤k
  else s.a≤e ∨ s.a≤k

theorem residual (h : L.Word s) {p}
    (g : volume L p≤complete s U V) (a : number L s.a p≤U)
    (u : E L s U V p+s.a>0)
    (k : K L s true U V p=s.b-1) :
    s.b-s.a≤E L s U V p := by
  have v : s.b∣K L s true U V p+1 := by rw [k,Nat.sub_add_cancel s.hb]
  have l := residue h g a v
  rw [mul_one] at l
  have := Nat.le_of_dvd u l
  omega

end Axis

end

end Twin.Rays
