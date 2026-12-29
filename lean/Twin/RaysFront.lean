import Twin.RaysNear
import Twin.SeamComplete

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start

structure Setup (s : Spec) (v : ℕ) where
  i : ℕ
  j : ℕ
  tier : Tier s i j

theorem get (s : Spec) (v : ℕ) : Nonempty (Setup s v) := by
  obtain ⟨i,j,k⟩ := tiers s
  exact ⟨i,j,k⟩

namespace Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

def big (s : Spec) (v : ℕ) := (3*v+2)*s.h
def base (s : Spec) (v : ℕ) := (3*v+1)*s.h
def num (s : Spec) (v : ℕ) := 2*s.m+big s v
abbrev Ix (s : Spec) (v : ℕ) := Fin (2*s.m) ⊕ Fin (big s v)
def cut := num s v+G.i+G.j

def enter (s : Spec) (v : ℕ) (i : Ix s v) : ℕ :=
  Sum.elim Fin.val (fun k => 2*s.m+k.val) i

def release (i : Ix s v) : ℕ :=
  Sum.elim (fun k => if k.val<G.i then num s v+k.val
    else 2*num s v+G.i-1-k.val)
    (fun k => if k.val<G.j then num s v+G.i+k.val
      else G.cut+big s v-1-k.val) i

def path : Line (Ix s v) where
  atTime e := if e.2 then G.release e.1 else enter s v e.1
  size := Sum.elim (fun _ => s.a) (fun _ => s.b)

theorem sizeA : s.a*(2*s.m)=2*s.L := by rw [mul_left_comm,s.a_mul_m]

theorem sizeB : s.b*big s v+2*s.L=capacity s v := by
  rw [big,mul_left_comm,s.b_mul_h,capacity]
  ring

theorem sizeD : s.b*base s v+3*s.L=capacity s v := by
  rw [base,mul_left_comm,s.b_mul_h,capacity]
  ring

theorem ib : G.i<2*s.m := by
  have := G.tier.cost
  exact Nat.lt_of_mul_lt_mul_left (show s.a*G.i<s.a*(2*s.m) by rw [sizeA];omega)

theorem jb : G.j<s.h := by
  have := G.tier.cost
  have := G.tier.first
  exact Nat.lt_of_mul_lt_mul_left (show s.b*G.j<s.b*s.h by rw [s.b_mul_h];omega)

theorem mid : G.j<base s v := by
  have := G.jb
  unfold base
  rw [add_mul,one_mul]
  omega

theorem within (s : Spec) (v) : base s v<big s v := by
  unfold base big
  exact Nat.mul_lt_mul_of_pos_right (by omega) s.h_pos

theorem last : G.j<big s v := G.mid.trans (within s v)

theorem len : Line.length (Ix s v)=2*num s v := by
  simp [Line.length,Ix,num,Nat.mul_comm]

theorem bound : G.cut≤Line.length (Ix s v) := by
  have := G.ib
  have := G.last
  rw [len]
  unfold cut num
  omega

theorem openAll (i : Ix s v) : G.path.l i < num s v := by
  cases i <;> simp only [leftEndpoint,path,enter,Sum.elim_inl,Sum.elim_inr,num,
    Bool.false_eq_true,↓reduceIte] <;> omega

theorem opens (i : Ix s v) : G.path.l i<G.cut :=
  (G.openAll i).trans_le (by unfold cut;omega)

theorem closes (i) : num s v≤G.path.r i ∧ G.path.r i < Line.length (Ix s v) := by
  have := G.ib
  have := G.last
  rw [len]
  cases i <;> simp only [rightEndpoint,path,release,Sum.elim_inl,Sum.elim_inr,cut,num,
    ↓reduceIte] <;> split <;> omega

end Setup
end Start

end

end Twin.Rays
