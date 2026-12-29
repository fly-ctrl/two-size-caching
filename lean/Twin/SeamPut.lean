import Twin.SeamPullJobs

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
namespace Joint
variable (h : Joint s L M n m)
variable {p : I → Bool} {q : J → Bool} {a : I → ℕ} {b : J → ℕ}
include h

theorem physical (l : Physical L p C a) (r : Physical M q C b)
    (d : ℕ) (f : ∀ i,n≤L.r i → d≤a i) (g : ∀ j,M.l j<m → b j+M.size j≤d) :
    Physical (merge L M n m) (Sum.elim p q) C (Sum.elim a b) := by
  constructor
  · rintro (i|j)
    · exact l.cell i
    exact r.cell j
  intro e
  let pre := atEvent (merge L M n m) (Sum.elim p q) e
  have one {i j} (u : pre (.inl i)) (v : pre (.inr j)) :
      Apart (a i) (L.size i) (b j) (M.size j) := by
    have m := Line.shared h.word (between h.word v) (between h.word u)
    have p := (h.back_cross (i,true) (j,false)).mp m
    exact .inr ((g j p.2).trans (f i p.1))
  rintro (i|i) (j|j) ne u v
  · obtain ⟨t,e',x⟩ := h.left_copy u
    obtain ⟨q,c,y⟩ := h.left_copy v
    have z := h.left.unique (e'.trans c.symm)
    subst q
    exact l.free _ _ _ (fun a => ne (congrArg Sum.inl a)) x y
  · exact one u v
  · exact (one v u).symm
  obtain ⟨t,e',x⟩ := h.right_copy u
  obtain ⟨q,c,y⟩ := h.right_copy v
  have z := h.right.unique (e'.trans c.symm)
  subst q
  exact r.free _ _ _ (fun a => ne (congrArg Sum.inr a)) x y
end Joint

variable {v : ℕ} {F : Formula v} {x : Bits v}
theorem small_home {r : chosen s F} {d : (unitNet s F).Id → ℕ}
    (g : Housed ((body s F).out 0) (capacity s v) 0 (body s F).duration
      (table s x) (stop s v) r d) (i) (u : (body s F).path.l i < split s F) :
    d i+(body s F).path.size i≤pre (table s x) 1 := by
  obtain ⟨b,c⟩ := (before i).mp u
  cases h : r i
  · obtain ⟨_,j,_,y,k,t⟩ := g.use _ h
    have z := g.first j y (by rw [k];exact b)
    rw [t,k] at z
    exact z.trans (increasing _ c)
  exact (g.first i h b).trans (increasing _ c)

end
end Twin.Seam
