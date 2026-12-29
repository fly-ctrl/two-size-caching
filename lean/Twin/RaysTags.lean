import Twin.RaysRanks

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

def day (i : Job) (b : Bool) := if b then i.r else i.l
def col (i : Job) (b : Bool) := if b then i.j else i.i
def kind (l b : Bool) := if b then (if l then 1 else 2) else (if l then 4 else 3)

variable {A B : Capsule.Board} {p q : ℕ} {b c : Bool}
def stamp (A : Capsule.Board) (n : ℕ) (i : A.N.Id) (b : Bool) :=
  day (A.N.job i) b*(n+1)+col (A.N.job i) b

theorem tag (A : Capsule.Board) (s : Spec) (n : ℕ) (i) (b) :
    (A.print s n).tag (i,b)=5*stamp A n i b+kind (A.lead i) b := by cases b <;> rfl

theorem bound (h : A.N.Good s n p q) (i) (b) : col (A.N.job i) b≤n := by
  cases b
  · exact (h.cols i).1
  exact (h.cols i).2

theorem compare (h : A.N.Good s n p q) (i j) (b c) :
    stamp A n i b≤stamp A n j c ↔ day (A.N.job i) b<day (A.N.job j) c ∨
      (day (A.N.job i) b=day (A.N.job j) c ∧ col (A.N.job i) b≤col (A.N.job j) c) :=
  Capsule.Board.radix_le (bound h i b) (bound h j c)

theorem observe {i j : Job} (a : matchJob R i j) (b) :
    R (day i b) (day j b) ∧ col i b=col j b := by
  cases b
  · exact ⟨a.1,a.2.2.1⟩
  exact ⟨a.2.1,a.2.2.2.1⟩

theorem see (m : Mirror R A B) (k : Clock R u v x y) (a : A.N.Good s n u v)
    (d : B.N.Good t n x y) (i j) (b c) :
    stamp A n i b≤stamp A n j c ↔ stamp B n (m.eqv i) b≤stamp B n (m.eqv j) c := by
  have l := observe (m.job i) b
  have r := observe (m.job j) c
  rw [compare a,compare d,l.2,r.2]
  have := k.steps l.1 r.1
  have := k.steps r.1 l.1
  omega

end Axis

end

end Twin.Rays
