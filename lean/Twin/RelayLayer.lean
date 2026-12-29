import Twin.RelayBypass

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def Layers (R : D → Env) {n : D → ℕ} (F : ∀ x,List (Triple (n x))) :=
  ∀ j,Flat R (fun x => (F x).map (fun t => (t j).val))

theorem corners (a : Easy R n) : Layers R (n:=fun x => 2*n x) (fun x => edges (n x)) := by
  intro j
  simp only [edges,List.map_ofFn]
  apply flat_of a
  intro T V q h i e
  exact ((num _ 2).mul e).add (num _ (if decide (j=0) then 0 else 1))

theorem Table.levels {G : ∀ x,Source (n x)} (a : Table R G) (b : Easy R n) :
    let F := fun x => CNF.build (G x)
    let y := fun x => 2*mass (G x)
    Easy R y ∧ Layers R (n:=y) (fun x => (F x).neg) ∧ Layers R (n:=y) (fun x => (F x).pos) := by
  have z := b.succ.add a.len
  refine ⟨(num _ 2).mul z,corners z,?_⟩
  intro j
  simp only [CNF.build,double,List.map_append,List.map_map]
  exact (corners z j).app (a.bypass b j)

variable {F : ∀ x,List (Triple (n x))}
theorem Layers.len (a : Layers R F) : Easy R (fun x => (F x).length) :=
  (a 0).len.congr fun _ => List.length_map _

theorem Layers.atIndex (a : Layers R F) (v : View R S p) (i : ∀ x,Fin (F (p x)).length)
    (e : Easy S (fun x => (i x).val)) (j) :
    Easy S (fun x => ((F (p x)).get (i x) j).val) := by
  apply ((a j).get v e).congr
  intro x
  simp [cell,List.getD_eq_getElem?_getD,(i x).isLt]

theorem Layers.pull (a : Layers R F) (v : View R S p) :
    Layers S (fun x => F (p x)) := fun j => (a j).pull v

end
end Twin.Relay

