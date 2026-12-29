import Twin.PaceClass

namespace Twin.Pace
open Finset Poly
noncomputable section

/-- One radix digit and its tail. -/
def push (r a b : ℕ) := a+r*b
theorem head_push {r a : ℕ} (h : a<r) (b : ℕ) : push r a b % r=a := by
  rw [push,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem tail_push {r a : ℕ} (h : a<r) (b : ℕ) : push r a b / r=b := by
  rw [push,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,zero_add]
theorem push_lt {r a b : ℕ} {m : ℕ} (h : a<r) (v : b<m) :
    push r a b < r*m := by
  have u := Nat.mul_le_mul_left r v
  rw [Nat.mul_succ] at u
  unfold push
  omega

structure Card where
  name : ℕ
  used : ℕ
  total : ℕ

namespace Card
def pack (r : ℕ) (a : Card) := push r a.name (push r a.used a.total)
def parse (r z : ℕ) : Card := ⟨z%r,z/r%r,z/r/r⟩

theorem exactness {r : ℕ} {a : Card} (h : a.name<r) (u : a.used<r) :
    parse r (pack r a)=a := by
  simp only [pack,parse,head_push h,tail_push h,head_push u,tail_push u]
theorem small {r : ℕ} {a : Card} (h : a.name<r) (u : a.used<r) (v : a.total<r) :
    pack r a < r*(r*r) := push_lt h (push_lt u v)
end Card

end
end Twin.Pace

