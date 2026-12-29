import Twin.CollarWord

namespace Twin.Collar
open Finset Direct

variable {s : Spec} {C k : ℕ}

theorem index_valid {u t : ℕ} (e : t + u ≤ C) (h : 0<u) : t/u < C/u := by
  have := Nat.div_le_div_right (c:=u) e
  rw [Nat.add_div_right _ h] at this
  exact this

theorem block {u t : ℕ} (h : u ∣ t) : t/u*u = t := Nat.div_mul_cancel h

theorem limit {u t : ℕ} (h : t < C / u) : t*u+u ≤ C := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right u h).trans (Nat.div_mul_le_self C u)

theorem touch {v u : ℕ} (s : Spec) (w : u ∣ v) (a : u=s.a) (t : ℕ) (e : v/u=t/u) :
    ¬Apart v u t s.b := by
  have r := block w
  have l := Nat.div_mul_le_self t u
  have g := Nat.lt_mul_div_succ t (show 0<u by rw [a];exact s.ha)
  rw [← e] at l
  rw [← e,Nat.mul_succ,Nat.mul_comm u,r] at g
  have := s.hab
  unfold Apart
  omega

variable {I : Type} [Fintype I] {L : Line I} {p : Obj I → Bool} {d : Obj I → ℕ}
  (w : C/s.a=k+2) (f : Valid (wrap s L) p d C)

def color (w : C/s.a=k+2) (f : Valid (wrap s L) p d C) (i : I) : Clock.Slot k :=
  ⟨d (.inl i)/s.a,by rw [← w];exact index_valid (f.1 (.inl i)).2 s.ha⟩

def inside (p : Obj I → Bool) (i : I) := p (.inl i)
def outside (p : Obj I → Bool) (j : Big I) := p (.inr j)

theorem measured : Direct.check L (inside p) (color w f) := by
  intro i h j b u v e
  have z : d (.inl i)/s.a = d (.inl j)/s.a := congrArg Fin.val e
  have g := f.2 (.inl i) h (.inl j) b (Nat.add_lt_add_left u _) (Nat.add_lt_add_left v _)
  change Apart _ s.a _ s.a at g
  have a : d (.inl i)=d (.inl j) :=
    (block (u:=s.a) (f.1 (.inl i)).1).symm.trans
      ((congrArg (fun t => t*s.a) z).trans (block (f.1 (.inl j)).1))
  have := s.ha
  unfold Apart at g
  omega

end Twin.Collar
