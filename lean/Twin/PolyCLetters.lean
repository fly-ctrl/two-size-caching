import Twin.PolyCUnique
import Mathlib.Tactic.DeriveFintype

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM

structure Letter (K : ℕ) where
  orig : Option Bool
  out : Option Bool
  home : Bool
  aux : Bool
  marks : Fin K → Bool
  deriving DecidableEq, Fintype

variable {K : ℕ}

def bare (K : ℕ) (a : Option Bool) : Letter K := ⟨a,none,false,false,fun _ => false⟩

def rawCode : Option Bool → ℕ
  | none => 0
  | some b => if b then 2 else 1

theorem rawCode_le (a : Option Bool) : rawCode a<3 := by
  cases a with
  | none => exact Nat.zero_lt_succ _
  | some b => cases b <;> decide

theorem raw_inj : Function.Injective rawCode := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => cases b <;> contradiction
  | some b =>
    cases y with
    | none => cases b <;> contradiction
    | some c => cases b <;> cases c <;> first | rfl | contradiction

theorem reading (x : Data) (i : ℕ) : rawCode x[i]?=initial x i := by
  unfold initial
  split
  · next h =>
      rw [List.getElem?_eq_getElem h]
      simp only [rawCode,flag,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
        Option.getD_some]
  next h =>
    rw [List.getElem?_eq_none (le_of_not_gt h)]
    rfl

noncomputable section

def code (a : Letter K) :=
  if a=bare K a.orig then rawCode a.orig else 3+Device.number a

theorem code_inj : Function.Injective (code (K:=K)) := by
  intro a b e
  unfold code at e
  split_ifs at e with x y y
  · exact x.trans ((congrArg _ (raw_inj e)).trans y.symm)
  · have := rawCode_le a.orig
    omega
  · have := rawCode_le b.orig
    omega
  exact Device.number_inj (Nat.add_left_cancel e)

def stamp (K : ℕ) : Letter K ↪ ℕ := ⟨code,code_inj⟩
theorem stamp_bare (K : ℕ) (a : Option Bool) : stamp K (bare K a)=rawCode a := by
  simp [stamp,code,bare]
instance : Nonempty (Letter K) := ⟨bare K none⟩
def outCode (K : ℕ) (z : ℕ) : ℕ :=
  rawCode ((Function.invFun (stamp K) z).out)
theorem decode_output (a : Letter K) : outCode K (stamp K a) = rawCode a.out := by
  rw [outCode,Function.leftInverse_invFun (stamp K).injective a]

end

end Counter

end
end Twin.Poly
