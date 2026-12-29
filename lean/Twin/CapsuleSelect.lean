import Twin.CapsuleTest

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {V M X N Y P U : Panel v}
    {i j k : Fin (Cols v)}

theorem shrink
    {l l' : Fin 3} {d : ℕ} {z : Bool}
    (a : Test s z i (tag v l) V M X) (b : Test s false j (tag v l') X N Y)
    (r : i<tag v l) (f : Mix.stays s M X i)
    (u : pre M (2*v+l.val) ≤ base s v+d*s.L) :
    pre N (2*v+l.val+1) ≤ base s v + (d+1)*s.L := by
  have g := fewer a r f u
  apply b.down (.inl rfl) (sL s v (d+1))
  rw [Nat.add_mul,one_mul]
  omega

theorem select
    (a : Test s true i (tag v 0) V M X)
    (b : Test s false j (tag v 1) X N Y)
    (c : Test s false k (tag v 2) Y P U)
    (r : i<tag v 0) (t : j<tag v 1) (u : k<tag v 2)
    (m : fixed s M)
    (f : Mix.stays s M X i) (g : Mix.stays s N Y j)
    (h : Mix.stays s P U k) : False := by
  have a1 := shrink (d:=0) a b r f (by simpa using (end_base m).le)
  have a2 : pre N (2*v+1)≤base s v+1*s.L := a1
  have b1 := shrink (d:=1) b c t g a2
  have b2 : pre P (2*v+2)≤base s v+2*s.L := b1
  have z : pre U (2*v+3)<base s v+2*s.L+2*s.L := fewer c u h b2
  have k0 : pre U (2*v+3)=capacity s v := c.right.all
  rw [k0,cap_add] at z
  omega

def tested (s : Spec) (σ : Bool) (e : Triple v) (V U : Panel v) :=
  ∃ A X B Y D,
    Test s true (side (e 0) σ) (tag v 0) V A X ∧
    Test s false (side (e 1) σ) (tag v 1) X B Y ∧
    Test s false (side (e 2) σ) (tag v 2) Y D U

theorem read_clause {σ e} (a : Filled s V) (g : (clause s σ e).Run (capacity s v) V U) :
    tested s σ e V U := by
  obtain ⟨H,l,q⟩ := g.split
  obtain ⟨I,w,z⟩ := q.split
  obtain ⟨u,h⟩ := test_read a l
  obtain ⟨m,b⟩ := test_read h.right w
  obtain ⟨k,c⟩ := test_read b.right z
  exact ⟨u,H,m,I,k,h,b,c⟩

end Twin.Capsule

