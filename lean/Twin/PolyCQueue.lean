import Twin.PolyCControl

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def pieces : Cmd → Queue → Finset Queue
  | .act a, l => {[Cmd.act a]++l}
  | .seq a b, l => insert (.seq a b::l) (pieces a (b::l) ∪ pieces b l)
  | .branch z a b,l => insert (.branch z a b::l) (pieces a l ∪ pieces b l)
  | .repeat z b a,l => insert (.repeat z b a::l) (pieces a (.repeat z b a::l))

theorem own (c : Cmd) (l : Queue) : c::l∈pieces c l := by cases c <;> simp [pieces]

def Covers (S : Finset Queue) (q : Queue) :=
  (unfoldOne q).yes∈S ∧ (unfoldOne q).no∈S

theorem nested (a : Cmd) (l : Queue) (S : Finset Queue) (h : l∈S)
    (b : pieces a l ⊆ S) : ∀ q ∈ pieces a l, Covers S q := by
  have self := b (own a l)
  induction a generalizing l with
  | act a =>
    intro q m
    have e : q = Cmd.act a::l := by simpa [pieces] using m
    subst q
    exact ⟨h,h⟩
  | seq a c y v =>
    rw [pieces] at b ⊢
    have d : pieces a (c::l) ⊆ S := fun _ e => b (mem_insert_of_mem (mem_union_left _ e))
    have f : pieces c l ⊆ S := fun _ e => b (mem_insert_of_mem (mem_union_right _ e))
    have t := f (own c l)
    intro q m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨d (own _ _),d (own _ _)⟩
    rcases mem_union.mp m with m|m
    · exact y _ t d (d (own _ _)) q m
    exact v _ h f t q m
  | branch z a c y v =>
    rw [pieces] at b ⊢
    have d : pieces a l ⊆ S := fun _ e => b (mem_insert_of_mem (mem_union_left _ e))
    have f : pieces c l ⊆ S := fun _ e => b (mem_insert_of_mem (mem_union_right _ e))
    intro q m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨d (own _ _),f (own _ _)⟩
    rcases mem_union.mp m with m|m
    · exact y _ h d (d (own _ _)) q m
    exact v _ h f (f (own _ _)) q m
  | «repeat» z u a y =>
    rw [pieces] at b ⊢
    have d : pieces a (.repeat z u a::l) ⊆ S := fun _ e => b (mem_insert_of_mem e)
    intro q m
    rcases mem_insert.mp m with rfl|m
    · cases u
      · exact ⟨h,d (own _ _)⟩
      exact ⟨d (own _ _),h⟩
    exact y _ self d (d (own _ _)) q m

def labels (c : Cmd) := insert ([] : Queue) (pieces c [])

theorem closed (c : Cmd) (q : Queue) (e : q∈labels c) : Covers (labels c) q := by
  have g : []∈labels c := mem_insert_self _ _
  rcases mem_insert.mp e with rfl|v
  · exact ⟨g,g⟩
  exact nested c _ _ g (fun _ m => mem_insert_of_mem m) q v

end Counter

end
end Twin.Poly
