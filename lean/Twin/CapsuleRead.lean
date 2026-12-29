import Twin.CapsuleValue

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {σ : Bool} {V U : Panel v} {e : Triple v}
    {x : Bits v}

theorem tested.ends (q : tested s σ e V U) : Filled s U ∧ descent V U := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := q
  exact ⟨c.right,a.next.trans (b.next.trans c.next)⟩

theorem tested.tells (q : tested s σ e V U) (m : fixed s V) (n : fixed s U)
    (w : ∀ i,x i≠σ → wrong s σ i V U) : hit σ x e := by
  obtain ⟨M,X,N,Y,P,a,b,c⟩ := q
  have g := a.next.fix (b.next.trans c.next) m n
  have h := b.next.fix c.next g n
  by_contra! z
  have u j := w (e j) (fun k => z ⟨j,k⟩)
  exact select a b c (side_lt _ _ _) (side_lt _ _ _) (side_lt _ _ _)
    (a.internal m g)
    (planted a m g ((u 0).focus (.refl _) (b.next.trans c.next)))
    (planted b g h ((u 1).focus a.next c.next))
    (planted c h n ((u 2).focus (a.next.trans b.next) (.refl _)))

inductive Route (s : Spec) (σ : Bool) : List (Triple v) → Panel v → Panel v → Prop
  | nil {V : Panel v} : Filled s V → Route s σ [] V V
  | cons {V W U : Panel v} {e : Triple v} {l : List (Triple v)} : tested s σ e V W → Route s σ l W U → Route s σ (e::l) V U

variable {es : List (Triple v)} {B : Block s (Cols v)}

theorem section_read (a : Filled s V) (h : (line s σ es B).Run (capacity s v) V U) :
    ∃ W, Route s σ es V W ∧ B.Run (capacity s v) W U := by
  induction es generalizing V with
  | nil => exact ⟨V,.nil a,h⟩
  | cons e es ih =>
    rw [line] at h
    obtain ⟨T,b,c⟩ := h.split
    have q := read_clause a b
    obtain ⟨W,g,l⟩ := ih q.ends.1 c
    exact ⟨W,.cons q g,l⟩

theorem Route.ends (h : Route s σ es V U) : Filled s U ∧ descent V U := by
  induction h with
  | nil h => exact ⟨h,.refl _⟩
  | cons q _ a => exact ⟨a.1,q.ends.2.trans a.2⟩

theorem Route.tells (h : Route s σ es V U) (a : fixed s V) (b : fixed s U)
    (g : ∀ i,x i≠σ → wrong s σ i V U) :
    ∀ e∈es,hit σ x e := by
  induction h with
  | nil => simp
  | cons q r ih =>
    have m := q.ends.2.fix r.ends.2 a b
    intro e p
    rcases List.mem_cons.mp p with rfl|l
    · exact q.tells a m (fun i z => (g i z).focus (.refl _) r.ends.2)
    exact ih m b (fun i z => (g i z).focus q.ends.2 (.refl _)) e l

end Twin.Capsule
