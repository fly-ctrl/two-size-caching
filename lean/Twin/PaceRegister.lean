import Twin.PaceColor

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

abbrev Tray := ℕ → ℕ → ℕ
def occupied (A : Slab) (t i j : ℕ) :=
  j≤A.n ∧ (j<A.n → i<A.c ∧ A.live t j)
def follows (A : Slab) (t j k : ℕ) :=
  (j<A.n → A.live (t+1) j → j=k) ∧ (k<A.n → A.live t k → j=k)

structure Basic (A : Slab) (f : Tray) : Prop where
  localTest : ∀ t, t≤A.T+1 → ∀ i, i≤A.c → A.occupied t i (f t i)
  unique : ∀ t, t≤A.T+1 → ∀ i, i≤A.c → ∀ j, j≤A.c → f t i<A.n → f t i=f t j → i=j
  carry : ∀ t, t<A.T+1 → ∀ i, i≤A.c → A.follows t (f t i) (f (t+1) i)
def seen (A : Slab) (f : Tray) (t j : ℕ) := ∃ i, i<A.c ∧ f t i=j
structure Register (A : Slab) (f : Tray) (p : A.Pick) : Prop extends A.Basic f where
  image : ∀ t, t≤A.T+1 → ∀ j : A.Job,
    A.seen f t j.val ↔ p j=true ∧ A.live t j.val

def sits (p : A.Pick) (d : A.Job → ℕ) (t i : ℕ) (j : A.Job) :=
  j∈selected p ∧ A.live t j.val ∧ d j=i

def pickOne (p : A.Pick) (d : A.Job → ℕ) : Tray :=
  fun t i => if e : ∃ j, sits p d t i j then e.choose.val else A.n

variable {p : A.Pick} {d : A.Job → ℕ}
theorem get {t i : ℕ} (e : pickOne p d t i < A.n) :
    sits p d t i ⟨_,e⟩ := by
  by_cases m : ∃ j, sits p d t i j
  · have a : pickOne p d t i=m.choose.val := by simp [pickOne,m]
    rw [show (⟨_,e⟩ : A.Job)=m.choose from Fin.ext a]
    exact m.choose_spec
  simp [pickOne,m] at e

theorem sits.eq (u : A.Palette (selected p) d)
    {t i : ℕ} {j : A.Job} (e : sits p d t i j) : pickOne p d t i=j.val := by
  have m : ∃ j, sits p d t i j := ⟨j,e⟩
  have v := m.choose_spec
  rw [pickOne,dif_pos m]
  exact congrArg Fin.val (u.2 _ v.1 _ e.1 (v.2.2.trans e.2.2.symm) _ v.2.1 e.2.1)

theorem toReg (u : A.Palette (selected p) d) : A.Register (pickOne p d) p := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t _ i _
    refine ⟨?_,?_⟩
    · unfold pickOne
      split
      · exact (Fin.isLt _).le
      exact le_rfl
    intro e
    obtain ⟨a,b,c⟩ := get e
    exact ⟨c ▸ u.1 _ a,b⟩
  · intro t _ i _ j _ a h
    have b : pickOne p d t j < A.n := h ▸ a
    have same : (⟨_,a⟩ : A.Job)=⟨_,b⟩ := Fin.ext h
    exact (get a).2.2.symm.trans ((congrArg d same).trans (get b).2.2)
  · intro t _ i _
    constructor
    · intro h a
      exact (sits.eq u (j:=⟨_,h⟩) ⟨(get h).1,a,(get h).2.2⟩).symm
    intro h a
    exact sits.eq u (j:=⟨_,h⟩) ⟨(get h).1,a,(get h).2.2⟩
  intro t _ j
  constructor
  · rintro ⟨i,_,e⟩
    have a := get (e.trans_lt j.isLt)
    rw [show (⟨_,e.trans_lt j.isLt⟩ : A.Job)=j from Fin.ext e] at a
    exact ⟨(sel_iff _ _).mp a.1,a.2.1⟩
  rintro ⟨b,h⟩
  have e := (sel_iff _ _).mpr b
  exact ⟨d j,u.1 _ e,sits.eq u ⟨e,h,rfl⟩⟩

theorem register (g : A.Geometry) (e : A.Fits p) :
    ∃ f, A.Register f p := by
  obtain ⟨d,u⟩ := palette g e
  exact ⟨_,toReg u⟩
end Slab

end
end Twin.Pace
