import Twin.RaysDecode

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {F : Formula v} {D : ℕ} {p : Seam.chosen s F}

theorem extract (a : Charge s ((Seam.body s F).out 0).N p (capacity s v) 0
      (Seam.body s F).duration D) (b : D<limit s) :
    ∃ W U d f, d≤D ∧ Seam.firstState s W ∧
      Walk (Seam.suffix s F) (capacity s v) W U 0 f d ∧
      ((Seam.body s F).out 0).N.starts p 0 1=pre W 1 := by
  let A := Seam.openSlab s v
  let B := Seam.suffix s F
  have h : Charge s ((A.out 0).N.plus (B.out (0+A.duration)).N) p
      (capacity s v) 0 (0+A.duration+B.duration) D := by
    rw [show 0+A.duration+B.duration=A.duration+B.duration by omega]
    exact a
  obtain ⟨d,f,i,x,y,z⟩ := divide (A.good 0) (B.good _) (A.moves 0) (B.moves _) h
  obtain ⟨U,e⟩ := B.close _ (p ∘ Sum.inr)
  let H := Plain.set s false false (Seam.raised v) 0
  let w := H.row (p ∘ Sum.inl)
  have l : Walk A (capacity s v) (fun j => Seam.raised v j*s.L) w 0
      (capacity s v-(A.out 0).N.level (p ∘ Sum.inl) (0+A.duration-1)) d := by
    refine ⟨0,_,x,?_,Plain.stops _ _ _ _ _ _,rfl⟩
    intro r
    rw [add_zero]
    refine (Plain.starts _ _ _ _ _ _ _ (.inl rfl)).trans_le ?_
    apply sum_le_sum
    intro j _
    split
    · exact Plain.upper s false false (Seam.raised v) 0 (p ∘ Sum.inl) j
    exact le_rfl
  have t := pure (s:=s) (W:=Seam.raised v) (c:=false) (z:=false)
      l (dvd_mul_left _ _) (by omega)
  rw [t] at l
  obtain ⟨q,o⟩ := l.packed
  refine ⟨w,U,f,_,by omega,(Plain.read q).1,⟨_,_,y,?_,e,rfl⟩,?_⟩
  · intro r
    exact (z r).trans_eq (congrArg₂ Nat.add
      (Plain.stops s false false (Seam.raised v) 0 (p ∘ Sum.inl) r) o)
  refine (Net.starts_plus (N:=(A.out 0).N) (M:=(B.out (0+A.duration)).N) p 0 1).trans ?_
  exact (congrArg (fun u => _ + u) ((B.good _).noStart (p ∘ Sum.inr) 0 1
    (.inl (A.moves 0)))).trans ((add_zero _).trans
      (Plain.starts s false false (Seam.raised v) 0 (p ∘ Sum.inl) 1 (.inl rfl)))

def change (s : Spec) := max s.x s.y - min s.x s.y
def gap (s : Spec) :=
  if s.x=s.y then s.ca else min (min s.ca s.cb) (change s)

theorem gap_eq (co : Nat.Coprime s.a s.b) : limit s=s.scale*gap s := by
  have g := Nat.gcd_mul_lcm s.a s.b
  rw [show s.a.gcd s.b=1 from co,one_mul] at g
  have l : s.L=s.scale := g
  have x : s.a*s.x=s.scale*s.ca := by simpa using (s.unit_price (.inl rfl)).symm
  have y : s.b*s.y=s.scale*s.cb := by simpa using (s.unit_price (.inr rfl)).symm
  simp only [limit,gap,change,l]
  split
  next e =>
    have r : s.a*s.x≤s.b*s.y := by rw [e];exact Nat.mul_le_mul_right _ s.hab.le
    rw [min_eq_left r,x]
  rw [x,y,Nat.mul_min_mul_left,Nat.mul_min_mul_left]

end Twin.Rays
