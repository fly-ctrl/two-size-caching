import Twin.RaysLimits

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
namespace Make
variable {s : Spec} {v : ℕ} (G : Source v)

open Start.Setup

theorem length (s : Spec) (es : List (Triple v)) :
    (copies s es).length=es.length*s.a := by
  induction es with
  | nil => simp [copies]
  | cons e l ih =>
    simp only [copies,List.flatMap_cons,List.length_append,List.length_replicate,
      List.length_cons,Nat.succ_mul] at *
    omega

theorem times (s : Spec) :
    (repeatAll s (formula G)).clauses=(2*mass G+2*G.length+1)*s.a := by
  have q := Key.clauses G
  rw [Formula.clauses] at q
  rw [Formula.clauses,repeatAll,formula]
  simp only [length,List.length_cons,← add_mul]
  congr 1
  omega

abbrev jobsAt (s : Spec) := num s (2*mass G)+(jobs s (repeatAll s (formula G))+s.h)
theorem card (s : Spec) : Fintype.card (Ix s (2*mass G) ⊕
    (unitNet s (repeatAll s (formula G))).Id)=jobsAt G s := by
  rw [Fintype.card_sum]
  unfold jobsAt
  refine congrArg₂ Nat.add ?_ (Seam.count _ _ (again s (front G)) 0)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  rfl

def small (s : Spec) (k d : ℕ) := 2*s.m+(1+d*(s.h+1))*k*s.m
def large (s : Spec) (n d : ℕ) := (3*n+2)*s.h+(2+d*(s.h+2))*(3*n+4)*s.h
def U (s : Spec) := small s (3*(2*mass G)+4) (3*(2*mass G+2*G.length+1)*s.a)
def V (s : Spec) := large s (2*mass G) (3*(2*mass G+2*G.length+1)*s.a)

variable (A : Start.Setup s (2*mass G))
theorem bill : price G A=U G s*s.ca+V G s*s.cb := by
  rw [price,height,optimum,Line.value,Fintype.sum_sum_type]
  simp only [Start.Setup.path,Sum.elim_inl,Sum.elim_inr,↓reduceIte,Spec.fee_a,
    Spec.fee_b,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [target,times]
  unfold big gain U V small large
  ring

end Make

end

end Twin.Rays
