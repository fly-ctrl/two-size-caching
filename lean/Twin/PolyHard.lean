import Twin.PolyFinite

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

theorem gate (M : Machine) {p : D → Data} (h : View tape R p)
    {T t i : D → ℕ} (b : Easy R T) (c : Easy R t) (u : Easy R i)
    {v : D → Fin 9 → ℕ} (a : ∀ j, Easy R (fun x => v x j)) :
    Fast R (fun x => localTest M (p x) (T x) (t x) (i x) (v x)) := by
  have z := (c.zero.imp (((a 0).eq (num _ M.start)).and
    ((a 1).zero.and ((a 2).eq (input h u)))))
  have f := (c.eq b).imp (member M.final (a 0))
  have r := (u.eq (a 1)).imp ((a 2).eq (a 3))
  have y := permitted M (a 0) (a 3) (a 6) (a 4) (a 5)
  have g := (a 7).eq (distance (a 1) (a 5))
  have j := (a 8).eq ((u.eq (a 1)).ite (a 4) (a 2))
  exact z.and (f.and ((c.lt b).imp (r.and (y.and (g.and j)))))

theorem uniform (M : Machine) (d : ℕ) : Uniform tape (tableau M d) := by
  have a : Easy tape (within d) := (raw.len.add (num _ 2)).pow d
  have u : Easy tape (fun x => width x (within d x)) := (raw.len.add a).succ
  refine ⟨a.succ.mul u,(num _ M.limit).add a,?_,?_⟩
  · intro T V p h t e j
    exact locations (h u) (e.div (h u)) (e.mod (h u)) j
  intro T V p h t e v f
  exact gate M h (h a) (e.div (h u)) (e.mod (h u)) (v:=v) f

theorem local_np {A : Language} (a : NP A) : LocalNP A := by
  obtain ⟨M,d,h⟩ := a
  exact ⟨9,tableau M d,uniform M d,fun x => (h x).trans (accepts_iff M d x)⟩

theorem hardness (s : Spec) (w : Want) {A : Language} (a : NP A) :
    ManyOne A (w.language s) :=
  (local_np a).hard s w

theorem hardness12 (u v : ℕ) (hu : 0<u) (hv : 0<v) (w : Want)
    {A : Language} (a : NP A) : ManyOne A (w.language (Reduction.oneTwo u v hu hv)) :=
  hardness _ _ a

end TM

end
end Twin.Poly

