import Twin.PolyMachineComplete

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

theorem permitted (M : Machine) {q a u b d : D → ℕ} (h : Easy R q) (g : Easy R a)
    (v : Easy R u) (l : Easy R b) (e : Easy R d) :
    Fast R (fun x => M.permit (q x) (a x) (u x) (b x) (d x)) := by
  have p (A : Finset Rule) :
      Fast R (fun x => Rule.mk (q x) (a x) (u x) (b x) (d x) ∈ A) := by
    induction A using Finset.induction_on with
    | empty => simpa using test R False
    | @insert i A _ f =>
      obtain ⟨s,t,y,m,n⟩ := i
      have c := (h.eq (num _ s)).and ((g.eq (num _ t)).and ((v.eq (num _ y)).and
        ((l.eq (num _ m)).and (e.eq (num _ n)))))
      exact (c.or f).congr fun _ => by simp
  exact ((h.eq v).and ((g.eq l).and e.zero)).or (p M.table)

theorem member (A : Finset ℕ) {i : D → ℕ} (a : Easy R i) :
    Fast R (fun x => i x ∈ A) := by
  induction A using Finset.induction_on with
  | empty => simpa using test R False
  | @insert i A _ h => exact ((a.eq (num _ i)).or h).congr fun _ => by simp

theorem distance {i d : D → ℕ} (a : Easy R i) (b : Easy R d) :
    Easy R (fun x => move (i x) (d x)) :=
  b.zero.ite a ((b.eq (num _ 1)).ite (a.sub (num _ 1)) a.succ)

theorem input {p : D → Data} (h : View tape R p) {i : D → ℕ} (a : Easy R i) :
    Easy R (fun x => initial (p x) (i x)) :=
  (a.lt (h raw.len)).ite ((raw.get h a).ite (num _ 2) (num _ 1)) (num _ 0)

theorem locations {N t i : D → ℕ} (n : Easy R N) (a : Easy R t) (c : Easy R i)
    (j : Fin 9) : Easy R (fun x => readAt (N x) (t x) (i x) j) := by
  have w := (n.add (num _ 5)).mul a
  have u := (n.add (num _ 5)).mul a.succ
  unfold readAt cellAddr
  split_ifs
  · exact (num _ 0).add w
  · exact (num _ 1).add w
  · exact (c.add (num _ 5)).add w
  · exact (num _ 2).add w
  · exact (num _ 3).add w
  · exact (num _ 4).add w
  · exact (num _ 0).add u
  · exact (num _ 1).add u
  · exact (c.add (num _ 5)).add u

end TM

end
end Twin.Poly

