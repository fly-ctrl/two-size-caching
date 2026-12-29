import Twin.PolyFlow

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def File.indexed (F : File) := ∀ t : Fin F.m, F.sym t.val < F.n
def File.twice (F : File) :=
  ∀ i : Fin F.n, ∃ u v : Fin F.m, u.val < v.val ∧
    ∀ t : Fin F.m, F.sym t.val=i.val ↔ t.val=u.val ∨ t.val=v.val

theorem indexed_iff (F : File) : F.W.Ok ↔ F.indexed := by
  constructor
  · intro h t
    exact h _ ((mem_cell _ _).mpr ⟨t,rfl⟩)
  intro h i y
  obtain ⟨t,rfl⟩ := (mem_cell _ _).mp y
  exact h t

theorem sym_get (F : File) (q : F.W.Ok) (t : Fin F.m) :
    F.sym t.val=((F.W.input q).req t).val := cell_get _ t

theorem typed_iff (F : File) (s : Spec) (g : F.W.Ok) :
    (F.W.input g).Twice s ↔ (∀ i : Fin F.n, s.size (F.size i.val)) ∧ F.twice := by
  unfold Input.Twice File.twice
  simp only [sym_get F g,size_get,Fin.ext_iff]
  rfl

theorem twice_iff (F : File) (s : Spec) : F.W.Twice s ↔ F.indexed ∧
    (∀ i : Fin F.n, s.size (F.size i.val)) ∧ F.twice := by
  constructor
  · rintro ⟨g,a⟩
    exact ⟨(indexed_iff _).mp g,(typed_iff _ _ _).mp a⟩
  rintro ⟨g,a⟩
  exact ⟨(indexed_iff _).mpr g,(typed_iff _ _ _).mpr a⟩

variable {F : D → File}

theorem Reader.indexed (a : Reader R F) : Fast R (fun x => (F x).indexed) := by
  unfold File.indexed
  apply a.m.all
  intro T V p h t e
  exact (a.sym h e).lt (h a.n)

theorem Reader.twice (a : Reader R F) : Fast R (fun x => (F x).twice) := by
  unfold File.twice
  apply a.n.all
  intro T V p h i e
  apply (h a.m).any
  intro T' V' q v u d
  apply (v (h a.m)).any
  intro L B r l b k
  apply Fast.and ((l d).lt k)
  apply (l (v (h a.m))).all
  intro L' B' s w j g
  exact ((a.sym (((h.thenView v).thenView l).thenView w) g).eq (w (l (v e)))).iff
    ((g.eq (w (l d))).or (g.eq (w k)))

theorem Reader.typed (a : Reader R F) (s : Spec) :
    Fast R (fun x => (F x).W.Twice s) :=
  (a.indexed.and ((a.sizes s).and a.twice)).congr fun _ => (twice_iff _ _).symm

end
end Twin.Poly

