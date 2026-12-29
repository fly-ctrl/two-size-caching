import Twin.RaysAll

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {s : Spec} {v : ℕ} {F : Formula v} {D : ℕ} {p : Seam.chosen s F}

theorem extract (a : Charge s ((Seam.body s F).out 0).N p (capacity s v) 0
      (Seam.body s F).duration D) (b : small s D) :
    ∃ W U d f, d=D ∧ Seam.firstState s W ∧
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
  have t := empty (s:=s) (W:=Seam.raised v) (c:=false) (z:=false)
      l (dvd_mul_left _ _) (b.part (by omega))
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

theorem force (ne : s.x≠s.y)
    (p : chosen s (repeatAll s F))
    (a : (body s (repeatAll s F)).path.Fits p (capacity s v))
    (x : front (body s (repeatAll s F)).path (Seam.split s (repeatAll s F))
         ((body s (repeatAll s F)).path.units p) < ((2*s.L:ℕ):ℝ))
    (h : Safe s D (width s (repeatAll s F)))
    (g : (body s (repeatAll s F)).path.value s p*s.scale+D=
      target s (repeatAll s F)*s.scale) : signedOff F := by
  obtain ⟨d,t⟩ := charged p (Capsule.Board.fits (readable _ _) a)
  have e := t.price
  rw [Nat.sub_zero,term,mul_comm s.scale] at e
  have y : d=D := Nat.add_left_cancel (e.trans g.symm)
  subst d
  rw [input_level,Nat.cast_lt] at x
  obtain ⟨W,U,_,f,rfl,k,b,j⟩ := extract t h.short
  exact decode ne k (j.symm.trans_lt x) b h

end Border

end

end Twin.Rays
