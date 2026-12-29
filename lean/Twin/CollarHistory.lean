import Twin.CollarRule

namespace Twin.Collar
open Finset Direct

variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {C : ℕ}
  {d : I → ℕ} {p : I → Bool}

theorem layout (w : L.Word s) (v : Valid L p d C) :
    w.input.Places true (L.retain p) C d := by
  refine ⟨fun _ i _ => v.1 i,?_⟩
  intro t i j ne hi hj
  obtain ⟨a,g⟩ := w.served hi
  obtain ⟨b,h⟩ := w.served hj
  rcases g with u|⟨_,u⟩ <;> rcases h with z|⟨_,z⟩
  · exact separate w v ne u z (Line.shared w a b) (Line.shared w b a)
  · exact witness w v ne u a z
  · exact (witness w v ne.symm z b u).symm
  exact (ne (((w.twice t i).mpr u).symm.trans ((w.twice t j).mpr z))).elim

theorem execute (w : L.Word s) (v : Valid L p d C) :
    w.input.Run true C (L.retain p) := by
  refine ⟨?_,?_,Capsule.counted (layout w v)⟩
  · intro i
    simp [Line.retain]
  intro t i h
  change i=w.req t ∨ _
  by_cases g : t.val=L.l i
  · exact .inl ((w.twice t i).mpr (.inl g)).symm
  right
  simp only [Line.retain] at *
  split at h
  · rw [if_pos (by omega),h]
  contradiction

theorem iff_valid (w : L.Word s) (a : Nonempty I) (z : ℕ) :
    w.input.Static s true C (L.budget s z) ↔
      ∃ p d, Valid L p d C ∧ z ≤ L.value s p := by
  constructor
  · rintro ⟨x,d,u,h,r⟩
    exact ⟨_,_,project w u h,(w.enough u _ a).mp r⟩
  rintro ⟨p,d,u,h⟩
  exact ⟨_,_,execute w u,layout w u,(w.enough (execute w u) _ a).mpr
    (by rw [w.hits_retain]; exact h)⟩

end Twin.Collar
