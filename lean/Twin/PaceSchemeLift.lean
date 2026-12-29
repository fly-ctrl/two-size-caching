import Twin.PaceScheme

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Scheme
variable {A : Scheme} {z : A.Form} {t u w : ℕ} (v : A.Valid z)

def address (h : A.Valid z) (t : ℕ) (i : Fin A.lanes) : A.street :=
  let l := min t A.steps
  let b : l≤A.steps := min_le_right _ _
  A.idx (⟨l,Nat.lt_succ_of_le b⟩,i,⟨z l i,(h.1 l b i).1⟩)

theorem address_eq (h : t≤A.steps) (i : Fin A.lanes) :
    A.layer (address v t i)=t ∧ A.lane (address v t i)=i ∧ A.symbol (address v t i)=z t i := by
  simp [layer,lane,symbol,address,min_eq_left h]

theorem paired (a : u≤A.steps) (b : w≤A.steps) (i j : Fin A.lanes)
    (ne : (u,i)≠(w,j)) :
    A.testPair (address v u i) (address v w j) := by
  obtain ⟨l,h,e⟩ := address_eq v a i
  obtain ⟨r,k,f⟩ := address_eq v b j
  rw [testPair,node,l,h,e,r,k,f]
  refine ⟨(v.1 u a i).2,?_,?_⟩
  · rintro rfl
    exact v.2.1 _ a i j (fun d => ne (by rw [d]))
  rintro rfl
  exact v.2.2 _ b _ _

theorem clique (a : A.yes) : A.graph.Clique A.steps := by
  obtain ⟨z,v⟩ := a
  refine ⟨address v,fun t h i => ?_,?_⟩
  · obtain ⟨l,h,_⟩ := address_eq v h i
    exact ⟨l,h⟩
  intro t b u c d w e f i j ne
  exact (A.link _ _).mpr ⟨paired v (by omega) (by omega) i j ne,
    paired v (by omega) (by omega) j i ne.symm⟩
end Scheme

end
end Twin.Pace

