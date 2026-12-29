import Twin.RaysCross

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable (e : Alike s t)
include e

theorem clean (n d) (z) : aligned (wash s n z d) (wash t n z d) := by
  have f (u) : aligned (flush s n u) (flush t n u) :=
    (slab e true u _).seq (slab e false false _)
  induction d with
  | zero => exact f _
  | succ _ ih => exact ih.seq (f _)

theorem check (σ z) (p : Triple v) (j) :
    aligned (test s σ z p j) (test t σ z p j) := by
  have a := clean e (Cols v) (s.h-1) z
  unfold test rinse
  rw [← e.h]
  exact a.seq ((mix e _).seq (slab e false false _))

theorem single (σ) (p : Triple v) :
    aligned (clause s σ p) (clause t σ p) :=
  (check e σ true p 0).seq ((check e σ false p 1).seq (check e σ false p 2))

theorem series (σ) (ps : List (Triple v)) {A : Block s (Cols v)} {B : Block t (Cols v)}
    (h : aligned A B) : aligned (line s σ ps A) (line t σ ps B) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact (single e σ p).seq ih

theorem alignedBody (F : Formula v) :
    aligned (body s F) (body t F) :=
  (slab e false false (raised v)).seq (series e false F.neg (series e true F.pos
    ((slab e true false _).seq (slab e false false _))))

end Axis

end

end Twin.Rays
