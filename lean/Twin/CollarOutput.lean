import Twin.CollarVisit

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout Clock
namespace Print
variable {D E : Type} {R : D → Env} {S : E → Env}

variable {n : D → ℕ} {G : ∀ x,Graph (n x)}
  (s : Spec) (k C : ℕ) (a : Matrix R G)

include a
theorem names :
    Flat R (fun x => (raw s (trace (G x) k).page (indices (G x) k)).sizes) := by
  have u := width k a
  have z : Easy R (fun x => Fintype.card (Obj (Id (G x) k))) :=
    ((num R 2).mul u).congr fun _ => dimensions.symm
  apply flat_of z
  intro T V p h j e
  exact (((e.lt (h u)).ite (num _ s.a) (num _ s.b))).congr
    fun x => (label_size (L:=(trace (G (p x)) k).line) s _ _).symm

theorem visits :
    Flat R (fun x => (raw s (trace (G x) k).page (indices (G x) k)).trace) := by
  have v : Easy R (fun x => (ordered (G x) s k).input.len) := by
    apply ((num R 4).mul (width k a)).congr
    intro x
    change _=Fintype.card (Obj (Id (G x) k))*2
    rw [dimensions]
    omega
  apply flat_of v
  intro T V p h j e
  exact (letters k (a.pull h) s e).congr fun x =>
    (answers (labels (indices (G (p x)) k)) (ordered (G (p x)) s k) (j x)).symm

theorem uniform {z : D → ℕ} (t : Easy R z) :
    Reader R (fun x => file (G x) s k C (z x)) := by
  have u := width k a
  have e := (num R 2).mul ((u.mul (num _ s.ca)).add (u.mul (num _ s.cb)))
  have c := ((a.size.mul (num _ (k+1))).add t).mul (num _ s.ca)
  refine ⟨⟨names s k a,visits s k a⟩,num _ C,(e.sub c).congr fun x => ?_⟩
  change _=cost (G x) s k (z x)
  rw [bill,cards]
  rfl

end Print

end Twin.Collar
