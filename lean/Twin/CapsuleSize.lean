import Twin.CapsuleWrite

namespace Twin.Capsule
open Finset Row

namespace Block
variable {s : Spec} {n : ℕ} {A B : Block s n} {k l t u : ℕ}
def Shape (A : Block s n) (k t : ℕ) :=
  (∀ z,(A.out z).N.count=k) ∧ A.duration=t

theorem Shape.seq (g : A.Shape k t) (h : B.Shape l u) :
    (A.seq B).Shape (k+l) (t+u) := by
  simp only [Shape,Block.seq,Board.plus,Net.count_plus,g.1,h.1,g.2,h.2,and_self,implies_true]
end Block

variable {s : Spec} {n v : ℕ}
theorem shape_plain (s : Spec) (c z : Bool) (W : Row n) :
    (Plain.slab s c z W).Shape ((∑ i,W i)*pieces s c) (s.time (each s c)) := by
  refine ⟨?_,rfl⟩
  intro t
  simp [Plain.slab,Copy.group,Plain.set,Bundle.count_net,sum_mul]

theorem shape_small (s : Spec) (n : ℕ) (z : Bool) :
    (plain s n true z).Shape (2*n*s.m) s.x := by
  simpa [plain,each,pieces,wide,Nat.mul_comm n 2] using shape_plain s true z (wide n)

theorem shape_big (s : Spec) (n : ℕ) :
    (plain s n false false).Shape (2*n*s.h) s.y := by
  simpa [plain,each,pieces,wide,Nat.mul_comm n 2] using shape_plain s false false (wide n)

theorem shape_anchor (s : Spec) (x : Bits v) p :
    (Plain.slab s false false (weight x p)).Shape ((3*v+4)*s.h) s.y := by
  simpa [each,pieces,weight_sum s x p] using shape_plain s false false (weight x p)

theorem shape_wash (s : Spec) (n d : ℕ) (z) :
    (wash s n z d).Shape ((d+1)*(2*n*s.m+2*n*s.h)) ((d+1)*(s.x+s.y)) := by
  induction d with
  | zero =>
    rw [zero_add,one_mul,one_mul]
    exact (shape_small s n z).seq (shape_big s n)
  | succ d ih =>
    rw [Nat.add_mul (d+1) 1,Nat.add_mul (d+1) 1,one_mul,one_mul]
    exact ih.seq ((shape_small s n false).seq (shape_big s n))

def per (s : Spec) (v : ℕ) :=
  2*Cols v*(s.h*(s.m+s.h)+s.m+2*s.h)-1

def days (s : Spec) := s.h*(s.x+s.y)+s.x+2*s.y

theorem shape_test (s : Spec) (σ z : Bool) (e : Triple v) (j) :
    (test s σ z e j).Shape (per s v) (days s) := by
  have r := shape_wash s (Cols v) (s.h-1) z
  rw [Nat.sub_add_cancel s.h_pos] at r
  refine ⟨?_,?_⟩
  · intro t
    let A := rinse s (Cols v) z
    let M := Mix.block s {side (e j) σ,tag v j}
    have g := Mix.count s {side (e j) σ,tag v j} (t+A.duration)
    rw [card_pair (side_lt _ _ _).ne] at g
    have h : ((M.out (t+A.duration)).N).count+2=Cols v*(2*s.m+2*s.h)+1 := g
    change ((A.out t).N.plus ((M.out (t+A.duration)).N.plus
      ((plain s (Cols v) false false).out (t+A.duration+M.duration)).N)).count=_
    rw [Net.count_plus,Net.count_plus,(shape_big s _).1]
    have u : (A.out t).N.count=s.h*(2*Cols v*s.m+2*Cols v*s.h) := r.1 t
    rw [u,per]
    rw [show 2*Cols v*(s.h*(s.m+s.h)+s.m+2*s.h)=
        s.h*(2*Cols v*s.m+2*Cols v*s.h)+Cols v*(2*s.m+2*s.h)+2*Cols v*s.h by ring]
    omega
  change (wash s (Cols v) z (s.h-1)).duration+(s.x+s.y+
    (plain s (Cols v) false false).duration)=_
  rw [r.2,(shape_big s _).2,days]
  ring

end Twin.Capsule
