import Twin.CapsuleSize

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {B : Block s (Cols v)} {l u : ℕ}

theorem line_shape (m : B.Shape l u) (σ) (es : List (Triple v)) :
    (line s σ es B).Shape (3*es.length*per s v + l) (3*es.length*days s + u) := by
  induction es with
  | nil => simpa [line] using m
  | cons e es ih =>
    have a := shape_test s σ true e 0
    have b := shape_test s σ false e 1
    have c := shape_test s σ false e 2
    rw [line,List.length_cons]
    convert (a.seq (b.seq c)).seq ih using 1 <;> first | rfl | ring

def Formula.clauses (F : Formula v) := F.neg.length + F.pos.length

def jobs (s : Spec) (F : Formula v) :=
  2*s.h*(3*v+4)+2*s.m*Cols v + 3*F.clauses*per s v
def finish (s : Spec) (F : Formula v) := 2*s.y+s.x+3*F.clauses*days s

theorem shape (s : Spec) (F : Formula v) :
    (circuit s F).Shape (jobs s F) (finish s F) := by
  have a := shape_anchor s (v:=v) (fun _ => true) 0
  have u := shape_anchor s (v:=v) (fun _ => false) 2
  have c := (shape_small s (Cols v) false).seq u
  have q := a.seq (line_shape (line_shape c true F.pos) false F.neg)
  unfold jobs finish Formula.clauses
  convert q using 1 <;> first | rfl | ring

theorem inhabited (s : Spec) (F : Formula v) : Nonempty ((circuit s F).out 0).N.Id := by
  apply Fintype.card_pos_iff.mp
  change 0<((circuit s F).out 0).N.count
  rw [(shape s F).1,jobs]
  have := s.h_pos
  positivity

def gain (s : Spec) := s.h*(s.m*s.ca+s.h*s.cb)+s.m*s.ca+2*s.h*s.cb
def target (s : Spec) (F : Formula v) :=
  (3*v+4)*(2*s.h*s.cb+s.m*s.ca+3*F.clauses*gain s)

theorem area (s : Spec) (F : Formula v) :
    (circuit s F).duration*capacity s v=target s F*s.scale := by
  have a : s.x*s.L=s.m*s.ca*s.scale := by
    unfold Spec.x Spec.scale
    conv_lhs => rw [← s.a_mul_m]
    ring
  have b : s.y*s.L=s.h*s.cb*s.scale := by
    unfold Spec.y Spec.scale
    conv_lhs => rw [← s.b_mul_h]
    ring
  rw [(shape s F).2,capacity,mul_left_comm,finish,days,target,gain]
  simp only [add_mul,mul_assoc,a,b]

end Twin.Capsule
