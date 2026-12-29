import Twin.RaysTraverse

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {v : ℕ} {V W U : Panel v} {σ : Bool} {p : Triple v} {A : Block s (Cols v)}

theorem series (ne : s.x≠s.y) (a : Filled s V) {es : List (Triple v)}
    (j : Records A (capacity s v) b)
    (u : Walk (line s σ (copies s es) A) (capacity s v) V U 0 f D)
    (h : Safe s D ((copies s es).length*charge s v+b)) :
    ∃ W k,Chain s σ es V W ∧ Walk A (capacity s v) W U 0 f k ∧ Safe s k b := by
  induction es generalizing V D with
  | nil =>
    simp only [copies,List.flatMap_nil,List.length_nil,zero_mul,zero_add] at h
    exact ⟨V,D,⟨.refl _ _,a,by simp⟩,u,h⟩
  | cons y es ih =>
    have m : copies s (y::es)=List.replicate s.a y ++ copies s es := by rw [copies,List.flatMap_cons];rfl
    rw [m,append] at u
    rw [m,List.length_append,List.length_replicate,add_mul,add_assoc] at h
    obtain ⟨W,d,k,i,l,t,g,z,r⟩ := many ne a (lineRec ne j σ (copies s es)) u h
    obtain ⟨X,o,q,v',b'⟩ := ih l z r
    refine ⟨X,o,⟨t.trans q.down,q.full,?_⟩,v',b'⟩
    intro e r'
    rcases List.mem_cons.mp r' with rfl|c
    · rcases g with g|⟨A,I,x,y,g⟩
      · have m := h.short
        unfold small at m
        rw [mul_comm s.a] at g
        omega
      exact ⟨A,I,x,y,g.trans q.down⟩
    obtain ⟨A,I,x,y,g⟩ := q.has e c
    exact ⟨A,I,t.trans x,y,g⟩

def width (s : Spec) (F : Formula v) := F.clauses*charge s v

theorem decode (ne : s.x≠s.y) {F : Formula v} (a : Seam.firstState s V)
    (k : pre V 1<2*s.L)
    (u : Walk (suffix s (repeatAll s F)) (capacity s v) V U 0 f D)
    (b : Safe s D (width s (repeatAll s F))) : signedOff F := by
  rw [width,Formula.clauses,repeatAll,add_mul] at b
  obtain ⟨P,i,m,g,z⟩ := series (es:=F.neg)
    (A:=line s true (copies s F.pos) (tail s v)) ne (Seam.general a)
    (lineRec ne (endBlock _) true _) u b
  obtain ⟨Q,j,r,y,w⟩ := series (es:=F.pos) ne m.full (endBlock s) g z
  have := tail_zero y w.short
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

end Border

end

end Twin.Rays
