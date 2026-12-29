import Twin.MistEnds

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {v : ℕ} (s : Spec) (σ z : Bool) (e : Triple v)

def one (j : Fin 3) :
    Ink (test s σ z e j) (capacity s v) (middle s v) (middle s v) .rear := by
  have p := profile s v
  have a : (side (e j) σ).val<2*v := by simp only [side]; split <;> omega
  have b : 2*v≤(tag v j).val := Nat.le_add_right _ _
  exact (p.washed z (s.h-1)).link ((Blend.together p a b).link p.large Rule.compare) Rule.test

def three :
    Ink (clause s σ e) (capacity s v) (middle s v) (middle s v) .rear :=
  (one s σ true e 0).link ((one s σ false e 1).link (one s σ false e 2) Rule.more) Rule.more

def through {A : Block s (Cols v)}
    (g : Ink A (capacity s v) (middle s v) (stop s v) .frozen) :
    ∀ es, Ink (line s σ es A) (capacity s v) (middle s v) (stop s v) .frozen
  | [] => g
  | i::l => (three s σ i).link (through g l) Rule.finish

def terminal (v) :
    Ink (tail s v) (capacity s v) (middle s v) (stop s v) .frozen :=
  ((profile s v).little false).join (anchor s v (fun _ => false) 2) Rule.stable
    (fun r => (limits s v r).1) False.elim

def chain (F : Formula v) :
    Ink (circuit s F) (capacity s v) (start s v) (stop s v) .frozen :=
  (anchor s v (fun _ => true) 0).join
    (through s false (through s true (terminal s v) F.pos) F.neg)
    Rule.stable (fun r => (limits s v r).2) False.elim

def amounts (F : Formula v) := (chain s F).fill 0

theorem both (F : Formula v) :
    let A := circuit s F
    let K := capacity s v
    let Z := target s F
    let x : Vector (A.out 0).N := fun i => (amounts s F i:ℝ)
    A.path.opt s (A.path.LP K) Z x ∧ A.path.opt s (A.path.forcedLP K) Z x :=
  optimum ((circuit s F).good 0) (by rw [zero_add,area,Nat.mul_comm]) ((chain s F).done 0)

end
end Twin.Mist
