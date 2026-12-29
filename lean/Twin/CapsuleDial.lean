import Twin.CapsulePlan
import Twin.PierViews

namespace Twin.Capsule
open Finset Row

open Pier
namespace Board
variable (A : Board) (s : Spec) (w : ℕ)

def lo (i : A.N.Id) := (A.N.job i).l*(w+1)+(A.N.job i).i
def hi (i : A.N.Id) := (A.N.job i).r*(w+1)+(A.N.job i).j
def print : Views A.N.Id where
  num := A.N.num
  lo i := 5*A.lo w i + if A.lead i then 4 else 3
  hi i := 5*A.hi w i + if A.lead i then 1 else 2
  d i := (A.N.job i).d
  fee i := s.fee (A.N.job i).d

variable {A s w} {T C : ℕ} {p : A.N.Pick}
theorem ready (h : A.N.Good s w 0 T) : (A.print s w).good s := by
  intro i
  refine ⟨?_,h.sizes i⟩
  have g : A.lo w i<A.hi w i :=
    Rank.radix (h.bounds i).2.1 (Nat.lt_succ_of_le (h.cols i).1)
  simp only [print]
  split <;> omega

theorem word (h : A.N.Good s w 0 T) : (A.print s w).raw.Word s := Views.trace (ready h)

theorem pack_before (h : A.N.Good s w 0 T) {i j : A.N.Id}
    (g : (A.N.job i).before (A.N.job j)) :
    (A.print s w).raw.r i<(A.print s w).raw.l j := by
  have e : A.hi w i ≤ A.lo w j := by
    rcases g with a|⟨a,b⟩
    · exact (Rank.radix (b:=(A.N.job j).i) a (Nat.lt_succ_of_le (h.cols i).2)).le
    rw [hi,lo,a]
    exact Nat.add_le_add_left b _
  apply Rank.lt _ _ (i:=(i,true)) (j:=(j,false))
  simp only [Views.tag,print,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

theorem radix_le {k q a b r : ℕ} (f : a≤r) (g : b≤r) :
    k*(r+1)+a≤q*(r+1)+b ↔ k<q ∨ (k=q ∧ a≤b) := by
  rcases lt_trichotomy k q with x|x|x
  · exact iff_of_true (Rank.radix x (Nat.lt_succ_of_le f)).le (.inl x)
  · simp [x]
  exact iff_of_false (not_le_of_gt (Rank.radix x (Nat.lt_succ_of_le g))) (by omega)

theorem watch (h : A.N.Good s w 0 T) (p : A.N.Pick) (t r) :
    (A.print s w).used p (5*(t*(w+1)+min r w)+4) = A.N.load p t r := by
  unfold Views.used Net.load Net.eval
  apply sum_congr rfl
  intro i _
  have f := (h.cols i).1
  have g := (h.cols i).2
  have e : (A.print s w).holds (5*(t*(w+1)+min r w)+4) i ↔
        Net.visible (A.N.job i) t r := by
    have l := radix_le (k:=(A.N.job i).l) (q:=t) f (min_le_right r w)
    have v := radix_le (k:=(A.N.job i).r) (q:=t) g (min_le_right r w)
    unfold Views.holds
    simp only [print,hi,lo,Net.visible]
    split <;> omega
  by_cases x : p i=true <;> simp [x,e,show (A.print s w).d i=(A.N.job i).d from rfl]

theorem fits (h : A.N.Good s w 0 T) (g : (A.print s w).raw.Fits p C) : A.N.Fits p C :=
  fun t r => (watch h p t r) ▸ Views.sample g _
end Board

end Twin.Capsule
