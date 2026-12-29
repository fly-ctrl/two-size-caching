import Twin.CollarGraph

namespace Twin.Collar
open Finset Direct

open Direct.Layout Clock

variable {n : ℕ} (G : Graph n) (k : ℕ)
theorem moment (e : Id G k × Bool) : (trace G k).stamp e=key G k e := rfl

theorem middle (u : Id G k) : ∃ e,(trace G k).stamp (u,false)<(trace G k).stamp e ∧
    (trace G k).stamp e < (trace G k).stamp (u,true) := by
  rcases u with ⟨i,j⟩|⟨e,b⟩
  · by_cases l : j.val=k+1
    · refine ⟨(.inl (i,Clock.head k),true),?_,?_⟩ <;>
        simp [moment,key,openAt,closeAt,Clock.head,mark,l]
      omega
    refine ⟨(.inl (i,Clock.tail k),false),?_,?_⟩ <;>
      simp [moment,key,openAt,closeAt,Clock.tail,mark,l]
    split_ifs <;> omega
  refine ⟨(.inl (x G e,Clock.head k),true),?_,?_⟩
  · exact Nat.add_lt_add_left (left _) _
  exact less (v:=hole k b) (edge G e).1 (inRange _)

theorem gap (s : Spec) (u : Obj (Id G k)) :
    (line G s k).l u+1<(line G s k).r u := by
  rcases u with i|j
  · obtain ⟨e,v,h⟩ := middle G k i
    have l := (trace G k).earlier v
    have r := (trace G k).earlier h
    change Fintype.card (Id G k)+(trace G k).line.atTime (i,false)+1<
      Fintype.card (Id G k)+(trace G k).line.atTime (i,true)
    omega
  change 0+j.val+1<3*Fintype.card (Id G k)+j.val
  omega

variable {I : Type} [Fintype I] {s : Spec} {L : Line I} (w : L.Word s)

theorem spaced (h : ∀ i,L.l i+1<L.r i) (t u : Fin w.input.len)
    (e : t.val+1=u.val) : w.input.req t≠w.input.req u := by
  intro z
  have a := (w.twice t _).mp z
  have b := (w.twice u (w.req u)).mp rfl
  have := h (w.req u)
  change t.val = L.l (w.req u) ∨ t.val=L.r (w.req u) at a
  omega

end Twin.Collar
