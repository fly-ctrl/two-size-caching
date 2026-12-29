import Twin.RaysGrain

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {v : ℕ} {V W U : Panel v} {σ : Bool} {p : Triple v} {A : Block s (Cols v)}

theorem testedRec (ne : s.x≠s.y) (σ z : Bool) (p : Triple v) (j) :
    Records (test s σ z p j) (capacity s v) (capacity s v) := by
  have w : s.L∣capacity s v := dvd_mul_left _ _
  suffices Records (test s σ z p j) (capacity s v) (0+(capacity s v+0)) by rwa [zero_add,add_zero] at this
  exact Records.seq (canonical w) (Records.seq (mix ne w _) (slab w false false _))

def charge (s : Spec) (v : ℕ) := capacity s v+(capacity s v+capacity s v)

theorem clauseRec (ne : s.x≠s.y) (σ) (p : Triple v) :
    Records (clause s σ p) (capacity s v) (charge s v) :=
  Records.seq (testedRec ne σ true p 0) (Records.seq (testedRec ne σ false p 1) (testedRec ne σ false p 2))

theorem lineRec (ne : s.x≠s.y) {a} (h : Records A (capacity s v) a)
    (σ) (es : List (Triple v)) :
    Records (line s σ es A) (capacity s v) (es.length*charge s v+a) := by
  induction es with
  | nil => rw [line,List.length_nil,zero_mul,zero_add];exact h
  | cons e es ih =>
    rw [line,List.length_cons,Nat.succ_mul,add_right_comm]
    rw [add_comm _ (charge s v)]
    exact Records.seq (clauseRec ne σ e) ih

theorem chainRec (ne : s.x≠s.y) (F : Formula v) :
    Records (suffix s F) (capacity s v) (F.clauses*charge s v) := by
  rw [Formula.clauses,add_mul]
  exact lineRec ne (lineRec ne (endBlock _) true F.pos) false F.neg

end Border

end

end Twin.Rays
