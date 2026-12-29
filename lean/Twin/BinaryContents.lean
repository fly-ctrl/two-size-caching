import Twin.BinaryTrim

namespace Twin.Binary
open Finset Poly
section

def body (F : File) := F.n :: (F.W.sizes ++ F.W.trace)
def entries (F : File) := F.C :: F.Z :: body F
def total (F : File) := (entries F).length

theorem file_size (F : File) : total F = F.n+F.m+3 := by
  simp [total,entries,body,File.n,File.m]

theorem legal {s : Spec} {F : File} {t : ℕ} (g : good s F) (a : Enough s (total F) t) :
    ∀ v∈body F,v<t := by
  have w := file_size F
  have u : F.n<t := by have := a.total;omega
  have r : F.m<t := by have := a.total;omega
  intro v z
  rw [body,List.mem_cons,List.mem_append] at z
  rcases z with rfl|y|y
  · exact u
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp y
    apply lt_of_le_of_lt _ a.large
    apply small_size
    rcases g.2 with ⟨_,h⟩|⟨_,h⟩
    · exact h.sizes i
    exact h.1 i
  rcases g.2 with ⟨l,h⟩|⟨o,_⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp y
    have q (b : Bool) (j : Fin F.n) :
        cell F.W.trace (if b then F.n+j.val else j.val)<t := by
      refine lt_trans (h.bound (j,b)) ?_
      rw [Line.length,Fintype.card_fin,←l]
      exact r
    rw [← cell_get _ i]
    by_cases k : i.val<F.n
    · exact q false ⟨i.val,k⟩
    have d : i.val<F.m := i.isLt
    have m := q true ⟨i.val-F.n,by omega⟩
    simpa [Nat.add_sub_of_le (le_of_not_gt k)] using m
  exact lt_trans (o v y) u

end
end Twin.Binary
