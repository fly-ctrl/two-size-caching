import Twin.SeamVessel

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Capsule.CNF

namespace Key
variable {v : ℕ} (G : Source v)

abbrev pad (n : ℕ) : Source (v+n) :=
  G.map fun c j => (Fin.castAdd n (c j).1,(c j).2)

theorem padded (n) : (∃ x,sat G x) ↔ ∃ x,sat (pad G n) x := by
  constructor
  · rintro ⟨x,h⟩
    let y : Bits (v+n) := fun i => if g : i.val<v then x ⟨i.val,g⟩ else false
    refine ⟨y,?_⟩
    intro c m
    obtain ⟨r,e,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,a⟩ := h _ e
    refine ⟨j,?_⟩
    change y (Fin.castAdd n (r j).1)=(r j).2
    simpa only [holds,y,Fin.val_castAdd,(r j).1.isLt,↓reduceDIte] using a
  rintro ⟨x,h⟩
  exact ⟨fun i => x (Fin.castAdd n i),fun c e => h _ (List.mem_map.mpr ⟨c,e,rfl⟩)⟩

theorem size (n) : mass (pad G n)=mass G+n := by
  simp only [mass,pad,List.length_map]
  omega

theorem clauses : (homogeneous G).clauses=2*mass G+2*G.length := by
  have u := clause_count G
  simp only [build,double,key,Formula.clauses,List.length_append,List.length_map,
    List.length_cons] at u
  simp only [homogeneous,source,Formula.clauses,double,List.length_append,List.length_map]
  omega

theorem length (n) : (homogeneous (pad G n)).clauses=2*(mass G+n)+2*G.length := by
  rw [clauses,size]
  simp only [pad,List.length_map]

theorem lock (n) : (∃ x,sat G x) ↔ signedOff (homogeneous (pad G n)) :=
  (padded G n).trans (reduction (pad G n))

end Key

end
end Twin.Seam
