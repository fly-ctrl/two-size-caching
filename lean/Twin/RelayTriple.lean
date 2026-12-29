import Twin.PolyCTimeClass
import Twin.MistComplete

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {r n v : ℕ}

def slots (r n : ℕ) := n+r*(n+1)
def node (r : ℕ) (i : Fin n) : Fin (slots r n) :=
  ⟨i.val,by unfold slots;omega⟩
def flagAt (i : Fin r) (j : Fin (n+1)) : Fin (slots r n) :=
  ⟨n+i.val*(n+1)+j.val,by
    have h := Nat.mul_le_mul_right (n+1) i.isLt
    rw [Nat.succ_mul] at h
    unfold slots
    omega⟩

/-- Every row starts unsatisfied and ends with a selected entry. -/
def pin (i : Fin v) (b : Bool) : Row3 v := fun _ => (i,b)
def enter (n : ℕ) (i : Fin r) := pin (flagAt i (0 : Fin (n+1))) true
def leave (n : ℕ) (i : Fin r) := pin (flagAt i (Fin.last n)) false

variable (color : Fin n → Fin r) (rel : Fin n → Fin n → Prop)

def relay (i : Fin r) (j : Fin n) : Row3 (slots r n) :=
  row (flagAt i j.castSucc,false) (flagAt i j.succ,true)
    (if color j=i then (node r j,true) else (flagAt i j.castSucc,false))

noncomputable def compare (r : ℕ) (i j : Fin n) : Row3 (slots r n) := by
  classical
  exact row (node r i,false) (node r j,false) (node r i,decide (i=j ∨ rel i j))

theorem pin_iff (x : Capsule.Bits v) (i : Fin v) (b : Bool) :
    CNF.check x (pin i b) ↔ x i=b :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

theorem relay_iff (x : Capsule.Bits (slots r n)) (i : Fin r) (j : Fin n) :
    CNF.check x (relay color i j) ↔
      (x (flagAt i j.castSucc)=true → x (flagAt i j.succ)=true ∨
        color j=i ∧ x (node r j)=true) := by
  rw [relay,row_iff]
  by_cases e : color j=i <;> cases h : x (flagAt i j.castSucc) <;> simp [holds,e,h]

theorem compare_iff (x : Capsule.Bits (slots r n)) (i j : Fin n) :
    CNF.check x (compare rel r i j) ↔
      (x (node r i)=true → x (node r j)=true → i≠j → rel i j) := by
  rw [compare,row_iff]
  cases a : x (node r i) <;> cases b : x (node r j) <;> simp [holds,a,b]
  all_goals tauto

end
end Twin.Relay
