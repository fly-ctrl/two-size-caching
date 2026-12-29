import Twin.PaceRegister

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

variable {f : Tray}
namespace Basic
variable (b : A.Basic f)
include b

theorem adjacent (t : ℕ) (h : t<A.T+1) (j : A.Job)
    (a : A.live t j.val) (c : A.live (t+1) j.val) :
    A.seen f t j.val ↔ A.seen f (t+1) j.val := by
  constructor
  · rintro ⟨i,l,e⟩
    have m := (b.carry t h i l.le).1 (e.trans_lt j.isLt) (e.symm ▸ c)
    exact ⟨i,l,m.symm.trans e⟩
  rintro ⟨i,l,e⟩
  have m := (b.carry t h i l.le).2 (e.trans_lt j.isLt) (e.symm ▸ a)
  exact ⟨i,l,m.trans e⟩

theorem connected (g : A.Geometry) (t : ℕ) (j : A.Job)
    (e : A.live t j.val) :
    A.seen f (g.start j) j.val ↔ A.seen f t j.val := by
  obtain ⟨u,v⟩ := (g.interval _ _).mp e
  clear e
  induction t,u using Nat.le_induction with
  | base => rfl
  | succ t p ih =>
    have a := (g.interval t j).mpr ⟨p,by omega⟩
    have c := (g.interval (t+1) j).mpr ⟨by omega,v⟩
    exact (ih (by omega)).trans (b.adjacent t (Nat.lt_succ_of_lt (g.before _ _ a)) j a c)

theorem recover (g : A.Geometry) :
    ∃ p, A.Register f p := by
  refine ⟨fun j => decide (A.seen f (g.start j) j.val),b,?_⟩
  intro t ht j
  rw [decide_eq_true_eq]
  constructor
  · intro u
    obtain ⟨i,d,e⟩ := u
    have m := ((b.localTest _ ht _ d.le).2 (e.trans_lt j.isLt)).2
    rw [e] at m
    exact ⟨(b.connected g _ _ m).mpr ⟨i,d,e⟩,m⟩
  rintro ⟨v,a⟩
  exact (b.connected g _ _ a).mp v

end Basic

theorem Register.reindex {p : A.Pick} (a : A.Register f p)
    (t : ℕ) (ht : t≤A.T+1) (u : ℕ → ℕ) (off : ∀ j, A.n≤j → u j=0) :
    (∑ i ∈ range A.c, u (f t i)) =
      ∑ j : A.Job, if p j=true ∧ A.live t j.val then u j.val else 0 := by
  let s := (range A.c).filter (fun i => f t i<A.n)
  have red : (∑ i ∈ range A.c, u (f t i))=∑ i ∈ s, u (f t i) := by
    rw [show s=_ from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    exact off _ (le_of_not_gt (by assumption))
  rw [red,←sum_filter]
  have cut (i : ℕ) (h : i∈s) := mem_range.mp (mem_filter.mp h).1
  apply sum_bij (fun i h => (⟨f t i,(mem_filter.mp h).2⟩ : A.Job))
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,(a.image t ht _).mp ⟨i,cut _ h,rfl⟩⟩
  · intro i h k l e
    exact a.unique t ht i (cut i h).le k (cut k l).le (mem_filter.mp h).2 (congrArg Fin.val e)
  · intro j h
    obtain ⟨i,l,e⟩ := (a.image t ht j).mpr (mem_filter.mp h).2
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr l,e.trans_lt j.isLt⟩,Fin.ext e⟩
  intro i h
  rfl

end Slab

end
end Twin.Pace

