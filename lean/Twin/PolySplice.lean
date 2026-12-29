import Twin.PolyBundle
import Mathlib.Algebra.BigOperators.Fin

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Sequence
variable {n : ℕ} (s : Spec) (t : ℕ) (M : Finset (Fin n)) (A : Tests n) (f : Pay)
def chunk (i : Fin A.length) := part s (A.get i) (t+i.val*duration s)
def before (r : ℕ) := ∑ i : Fin A.length,
  if i.val < r then (chunk s t A i).count else 0

theorem chunk_zero : chunk s t (M::A) 0=part s M t := by simp [chunk]
theorem chunk_tail (i : Fin A.length) :
    chunk s t (M::A) i.succ=chunk s (advance s t) A i := by
  have h : t + (i.val+1)*duration s = advance s t + i.val*duration s := by
    unfold advance Gate.finish duration
    ring
  simp [chunk,h]
theorem consSum (g : Fin (M::A).length → ℕ) :
    ∑ i, g i = g 0 + ∑ i : Fin A.length, g i.succ :=
  Fin.sum_univ_succ (n:=A.length) g

theorem before_zero : before s t A 0=0 := by simp [before]
theorem before_cons (r : ℕ) : before s t (M::A) (r+1)=
    (part s M t).count + before s (advance s t) A r := by
  unfold before
  rw [consSum M A]
  simp only [Fin.val_zero,Nat.zero_lt_succ,↓reduceIte,chunk_zero,Fin.val_succ,
    Nat.succ_lt_succ_iff,chunk_tail]

theorem tally_cons : tally (build s t (M::A)) f =
    tally (part s M t) f + tally (build s (advance s t) A)
      (shift f (part s M t).count) := by
  simp only [build,part,tally_plus,Net.count_plus,shift_add,Nat.add_assoc]

theorem tally_build : tally (build s t A) f =
    (∑ i : Fin A.length, tally (chunk s t A i) (shift f (before s t A i.val))) +
    tally (check s n (t+A.length*duration s)).net (shift f (before s t A A.length)) := by
  induction A generalizing t f with
  | nil => simp [build,before_zero,shift_zero]
  | cons M A ih =>
    rw [tally_cons,ih,consSum M A]
    have h : t+(A.length+1)*duration s=advance s t+A.length*duration s := by
      unfold advance Gate.finish duration
      ring
    simp only [Fin.val_zero,before_zero,shift_zero,chunk_zero,Fin.val_succ,
      before_cons,shift_add,chunk_tail,h,Nat.add_assoc,List.length_cons]

end
end Twin.Poly
