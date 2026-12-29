import Twin.PledgeDecoded

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Capsule.CNF
variable {v n C k Z : ℕ} {s : Spec} {V W : Row n} {A : Block s n}

theorem Good.finalized {p : Plan A} (u : Good p C V W k) (g : A.duration*C=Z*s.scale) :
    A.path.value s (p 0).1+k*s.ca=Z ∧ executes A.valid C (p 0).1 (p 0).2 := by
  obtain ⟨h,a⟩ := u 0
  refine ⟨Nat.eq_of_mul_eq_mul_right s.scale_pos (a.trans g),fun b => ?_⟩
  exact ⟨A.valid.inject (Board.possible (A.good 0) h.toStored b),
    Board.places (A.good 0) h.toStored b⟩

def answer (s : Spec) (g : Source v) : List ℕ :=
  let p := write s (CNF.build g) (guess g) 0
  roll ((circuit s (CNF.build g)).out 0).N.num p.1 p.2

theorem exact_loss (s : Spec) (g : Source v) :
    realized s (Relay.pathFile s g) (Relay.cacheFile s g) (answer s g) := by
  let F := CNF.build g
  let A := circuit s F
  let p := write s F (guess g) 0
  let c := (A.out 0).N.num
  let C := capacity s (2*mass g)
  let Z := target s F
  have u := written s (CNF.build g) (guess g)
  rw [CNF.near] at u
  have f := u.finalized (area s _)
  rw [one_mul] at f
  have a := Relay.listed c A.path C Z
  have r := recovered (L:=A.path) c p.1 p.2 C Z
  have b := Relay.sheets s g
  refine decoded r.1 b.1 (a.word A.valid) (upper b.2.2.1 (a.word A.valid)) ?_ ?_
  · change (Poly.sheet c A.path C Z).line.value s (kept (roll c p.1 p.2)) + _ = _
    rw [r.2.1,equal_value a]
    exact f.1
  change executes (a.word A.valid) C (kept (roll c p.1 p.2)) (home (roll c p.1 p.2))
  rw [r.2.1,r.2.2]
  exact move a f.2

end
end Twin.Pledge

