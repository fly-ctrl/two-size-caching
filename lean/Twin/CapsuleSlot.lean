import Twin.CapsuleMixPrice

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {C : ℕ} {A B : Board}
    {p : A.N.Pick} {q : B.N.Pick} {d : A.N.Id → ℕ} {e : B.N.Id → ℕ}

theorem Stored.add (a : Stored A C p d) (b : Stored B C q e)
    (k : ∀ i j,p i=true → q j=true → loose (A.N.job i) (B.N.job j) (d i) (e j)) :
    Stored (A.plus B) C (Sum.elim p q) (Sum.elim d e) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|j)
    · exact a.cell i
    exact b.cell j
  · rintro (i|i) (j|j) ne x y
    · exact a.free i j (fun eq => ne (congrArg Sum.inl eq)) x y
    · exact k i j x y
    · exact (k j i y x).swap
    exact b.free i j (fun eq => ne (congrArg Sum.inr eq)) x y
  rintro (i|i) x
  · obtain ⟨m,j,l,r,f,k'⟩ := a.use i x
    exact ⟨m,.inl j,l,r,f,k'⟩
  obtain ⟨m,j,l,r,f,k'⟩ := b.use i x
  exact ⟨m,.inr j,l,r,f,k'⟩

variable {n : ℕ} {V : Row n} {i j : Fin n} {f g x y : ℕ}

def window (V : Row n) (i : Fin n) (x f : ℕ) :=
  pre V i.val ≤ x ∧ x+f≤pre V (i.val+1)

theorem window.apart (a : window V i x f) (b : window V j y g) (h : i≠j) :
    Apart x f y g := by
  rcases lt_or_gt_of_ne h with z|z
  · exact .inl (a.2.trans ((increasing V z).trans b.1))
  exact .inr (b.2.trans ((increasing V z).trans a.1))

theorem Copy.Supply.window {B : Bundle n} {D : Row n} (h : Copy.Supply B D)
    (w : ∀ i,D i≤V i) (i : Copy.Ix B) :
    Capsule.window V i.1 (Copy.location B D V i) (B.task i.1).d := by
  rw [Capsule.window,pre_step]
  exact ⟨(h.range V i).1,(h.range V i).2.trans (Nat.add_le_add_left (w i.1) _)⟩

namespace Mix
variable {M : Finset (Fin n)} {F : Row n} {k : ℕ}
def slot (s : Spec) (V : Row n) (r : Fin n) := pre V (r.val+1)-s.a
theorem slot_inside (s : Spec) (b : banded s C V) (r : Fin n) :
    window V r (slot s V r) s.a := by
  rw [window,slot,pre_step]
  have := s.a_le
  have := b.2 r
  omega

theorem stored_back (s : Spec) (b : banded s C V) (r : Fin n) (t : ℕ) :
    Stored ⟨back s n t,fun _ => true⟩ C (fun _ => true) (fun _ => slot s V r) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have x := slot_inside s b r
    refine ⟨Nat.dvd_sub (b.divides (Or.inl rfl) _) (dvd_refl s.a),
      x.2.trans ((pre_le _ _).trans_eq b.1)⟩
  · intro i j a
    exact (a (Subsingleton.elim (α:=Unit) i j)).elim
  intro i z
  contradiction
end Mix

end Twin.Capsule

