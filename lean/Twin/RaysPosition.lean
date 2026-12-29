import Twin.RaysWhole

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

variable {X Y d : ℕ}

theorem next (u : X<Y) : d*X+d≤d*Y := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left d u

theorem interval (x : X≠Y) : Apart (d*X) d (d*Y) d :=
  (lt_or_gt_of_ne x).imp next next

def home (s : Spec) (v : ℕ) : Ix s v → ℕ :=
  Sum.elim (fun k => s.a*k.val) (fun k => 2*s.L+s.b*k.val)

theorem cells (i : Ix s v) :
    G.path.size i∣home s v i ∧ home s v i+G.path.size i≤capacity s v := by
  have q := sizeA (s:=s)
  have r := sizeB (s:=s) (v:=v)
  rcases i with i|i
  · change s.a∣s.a*i.val ∧ s.a*i.val+s.a≤_
    have := next (d:=s.a) i.isLt
    exact ⟨dvd_mul_right ..,by omega⟩
  change s.b∣2*s.L+s.b*i.val ∧ 2*s.L+s.b*i.val+s.b≤_
  have := next (d:=s.b) i.isLt
  exact ⟨dvd_add (dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) _) (dvd_mul_right ..),
    by omega⟩

theorem away {i j : Ix s v} (x : i≠j) :
    Apart (home s v i) (G.path.size i) (home s v j) (G.path.size j) := by
  have q := sizeA (s:=s)
  rcases i with i|i <;> rcases j with j|j
  · exact interval (fun h : i.val=j.val => x (congrArg Sum.inl (Fin.ext h)))
  · have := next (d:=s.a) i.isLt
    exact .inl (show s.a*i.val+s.a≤2*s.L+s.b*j.val by omega)
  · have := next (d:=s.a) j.isLt
    exact .inr (show s.a*j.val+s.a≤2*s.L+s.b*i.val by omega)
  have h : i.val≠j.val := fun a => x (congrArg Sum.inr (Fin.ext a))
  change Apart (2*s.L+s.b*i.val) s.b (2*s.L+s.b*j.val) s.b
  have d := interval (d:=s.b) h
  unfold Apart at *
  omega

theorem red : Low G.path (fun _ => true) (capacity s v) G.cut (s.L+s.a) := by
  refine ⟨home s v,⟨G.cells,fun _ _ _ h _ _ => G.away h⟩,?_⟩
  rintro (i|j) u
  · exact G.tier.first.trans (Nat.mul_le_mul_left _ ((G.leave_small i).mp u))
  change s.L+s.a≤2*s.L+s.b*j.val
  have := s.a_le
  omega

theorem best (x) (h : G.path.LP (capacity s v) x) :
    G.path.profit s x≤G.path.value s (fun _ => true) := by
  rw [Line.profit,Line.value,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have k := Nat.cast_pos (α:=ℝ) |>.mpr (s.pos (G.word.sizes i))
  simp only [↓reduceIte]
  rw [div_le_iff₀ k, mul_comm (s.fee (G.path.size i):ℝ)]
  exact mul_le_mul_of_nonneg_right (h.1 i).2 (Nat.cast_nonneg _)

theorem opt (F : Formula v) (b : begins (repeatAll s F)) :
    (G.file F).opt s ((G.file F).LP (capacity s v)) (G.height F) (G.point F) ∧
    (G.file F).opt s ((G.file F).forcedLP (capacity s v)) (G.height F) (G.point F) := by
  obtain ⟨_,u,r⟩ := G.red
  have t : s.L+s.a≤capacity s v := by rw [cap_add];have := s.a_le;omega
  exact (G.joint (repeatAll s F)).joined (u.lastLP G.word G.opens t r) (frontLP s b)
    (whole G.word (fit G.word u) G.best) (optimal s b).1

end Start.Setup

end

end Twin.Rays
