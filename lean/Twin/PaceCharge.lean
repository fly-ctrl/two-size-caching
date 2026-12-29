import Twin.PaceDecodeTray

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

variable (A)
def base (t : ℕ) :=
  if t<A.T then ∑ j : A.Job, A.load t j.val false else 0
def extraLoad (t j : ℕ) :=
  if j<A.n then A.load t j true - A.load t j false else 0
def earn (t j : ℕ) :=
  if j<A.n ∧ A.opens t j then A.profit j else 0
def usage (f : Tray) (t i : ℕ) :=
  A.base t + ∑ j ∈ range i, A.extraLoad t (f t j)
def gain (f : Tray) (t i : ℕ) :=
  ∑ j ∈ range i, A.earn t (f t j)
def total := ∑ j : A.Job, A.profit j.val

variable {A} {f : Tray} {p : A.Pick}
namespace Register
variable (a : A.Register f p)
include a
theorem used (g : A.Geometry) (t : ℕ) (ht : t≤A.T+1) :
    A.usage f t A.c = if t<A.T then ∑ j, A.load t j.val (p j) else 0 := by
  have v := a.reindex _ ht (A.extraLoad t)
    (fun j e => if_neg (not_lt.mpr e))
  rw [usage,v,base]
  split
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [extraLoad,if_pos j.isLt]
    by_cases h : A.live t j.val
    · cases b : p j
      · simp
      simp only [h,and_self,↓reduceIte]
      exact Nat.add_sub_of_le (g.mono _ _)
    simp only [h,and_false,↓reduceIte,add_zero]
    cases b : p j
    · rfl
    exact g.off _ _ h
  next h =>
    rw [zero_add]
    apply sum_eq_zero
    intro j _
    exact if_neg (fun b => h (g.before _ _ b.2))

theorem bounded (g : A.Geometry) :
    A.Fits p ↔ ∀ t, t≤A.T+1 → A.usage f t A.c ≤ A.c := by
  constructor
  · intro e t ht
    rw [a.used g _ ht]
    split
    · exact e ⟨_,by assumption⟩
    exact Nat.zero_le _
  intro e t
  have y := e t.val (by omega)
  rw [a.used g _ (by omega),if_pos t.isLt] at y
  exact y

end Register
namespace Geometry
variable (g : A.Geometry)
def past (p : A.Pick) (t : ℕ) :=
  ∑ j, if p j=true ∧ g.start j<t then A.profit j.val else 0
theorem past_zero (p : A.Pick) : g.past p 0=0 := by simp [past]
theorem past_full (p : A.Pick) : g.past p A.T=A.value p := by
  simp [past,value,g.left]
theorem past_le (p : A.Pick) (t : ℕ) : g.past p t≤A.total := by
  apply sum_le_sum
  intro j _
  split <;> simp
theorem past_step (a : A.Register f p) (t : ℕ) (ht : t≤A.T+1) :
    g.past p (t+1) = g.past p t + A.gain f t A.c := by
  have v := a.reindex _ ht (A.earn t)
    (fun j e => if_neg (fun b => (not_lt.mpr e) b.1))
  rw [gain,v,past,past,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [earn,g.opening, j.isLt,true_and]
  by_cases h : t=g.start j
  · subst t
    simp [g.first j]
  have u : g.start j<t+1 ↔ g.start j<t := by omega
  simp [h,u]
end Geometry

end Slab

end
end Twin.Pace

