import Twin.RelayChecks

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def part {n : ℕ} (G : Source n) (i : Fin G.length) (j : Fin 2) :=
  if j=0 then CNF.fst G i else CNF.snd G i

theorem rect {n} (G : Source n) : CNF.rest G = rectangle (part G) := by
  rw [rectangle,List.ofFn_mul,CNF.rest,List.flatMap_def,List.finRange,List.map_ofFn]
  congr 2
  funext i
  have h (j : Fin 2) (t : Fin (G.length*2)) (e : t.val=i.val*2+j.val) :
      t.divNat=i ∧ t.modNat=j := by
    have w : t=finProdFinEquiv (i,j) :=
      Fin.ext (show t.val=j.val+2*i.val by omega)
    subst t
    exact Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i,j))
  simp only [List.ofFn_succ,List.ofFn_zero,Function.comp_apply]
  have u := h 0 ⟨i.val*2,by have := i.isLt;omega⟩ rfl
  have v := h 1 ⟨i.val*2+1,by have := i.isLt;omega⟩ rfl
  simp [u.1,u.2,v.1,v.2,part]

variable {G : ∀ x,Source (n x)}

theorem Table.bypass (a : Table R G) (b : Easy R n) :
    Table R (fun x => CNF.key (G x)) := by
  have t : Table R (fun x => CNF.rest (G x)) := by
    simp only [rect]
    apply box a.len (num _ 2)
    intro T V q v i j d e
    have m := a.atIndex v i d
    have ed : Easy V (fun x => (extra (G (q x)) (i x)).val) := (v b).succ.add d
    have f : Easy V (fun x => (flag (G (q x))).val) := v b
    have y : Entry V (fun x => CNF.fst (G (q x)) (i x)) :=
      triple (a:=fun x => shift _ ((G (q x)).get (i x) 0))
        (b:=fun x => shift _ ((G (q x)).get (i x) 1)) (m 0) (m 1) (typed ed true)
    have z : Entry V (fun x => CNF.snd (G (q x)) (i x)) :=
      triple (b:=fun x => shift _ ((G (q x)).get (i x) 2))
        (typed ed false) (m 2) (typed f true)
    intro l
    apply (e.zero.ite (y l) (z l)).congr
    intro x
    by_cases g : j x=0
    · simp [g,part]
    have z : (j x).val≠0 := fun u => g (Fin.ext u)
    simp [g,z,part]
  intro j
  simp only [CNF.key,List.map_cons]
  exact (typed (a:=fun x => flag (G x)) b false).cons (t j)

end
end Twin.Relay
