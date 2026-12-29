import Twin.RaysMany

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {V U : Panel v} {σ : Bool} {F : Formula v}

def repeatAll (s : Spec) (F : Formula v) : Formula v :=
  ⟨copies s F.neg,copies s F.pos⟩

theorem Chain.all {es : List (Triple v)} {x : Bits v}
    (a : Chain s σ es V U) (u : Top s V) (d : Bot s U)
    (k : ∀ i,x i≠σ → wrong s σ i V U) :
    ∀ e∈es,hit σ x e := by
  intro e h
  obtain ⟨A,X,z,y,g⟩ := a.has e h
  exact intact y (z.higher u) (g.lower d) (fun i t => Floors.focus (k i t) z g)

theorem decode (co : Nat.Coprime s.a s.b) {f D} (a : Seam.firstState s V)
    (k : pre V 1<2*s.L)
    (u : Walk (Seam.suffix s (repeatAll s F)) (capacity s v) V U 0 f D)
    (b : D<limit s) : ∃ x,F.sat x ∧ Seam.off x := by
  obtain ⟨P,i,l,m,g⟩ := series (es:=F.neg)
    (B:=line s true (copies s F.pos) (tail s v)) co (Seam.general a) u b
  obtain ⟨Q,j,n,r,y⟩ := series (es:=F.pos) co m.full g (by omega)
  have := tail_zero y (by omega)
  rw [this] at y
  have o : Floors s Q (stop s v) := Floors.mono (squeeze y.packed.1)
  have hi : Top s V := Seam.prefix_limit a k
  have lo : Bot s (stop s v) := fun k i => (grid_fixed s (v:=v) _ _ k i).ge
  refine ⟨value s P,⟨m.all hi ((r.down.trans o).lower lo) (fun _ g => value_neg (.refl _) g),
    r.all (m.down.higher hi) (o.lower lo) (fun _ g => value_pos (.refl _) g)⟩,?_⟩
  intro i t
  apply decide_eq_false
  rw [high,t,show 3*0*s.L=0 by simp,zero_add]
  exact (m.down 1 (by omega) 2 k).not_ge

end Twin.Rays
