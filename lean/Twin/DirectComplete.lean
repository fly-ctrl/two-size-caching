import Twin.DirectColors

namespace Twin.Direct
open Finset

namespace Layout
open Clock
variable {n : ℕ} (G : Graph n) (k : ℕ)

variable (S : Finset (Fin n))

theorem toward (i j : Fin n) (u : Slot k) {r} (g : r<gap k)
    :
    mark k i.val (openAt u) ≤ mark k j.val r →
    mark k j.val r ≤ mark k i.val (closeAt u) →
    i=j ∧ openAt u ≤ r ∧ r≤ closeAt u := by
  intro h t
  obtain ⟨a,b⟩ := stuck h t (inRange u) g
  exact ⟨Fin.ext a,b⟩

theorem legal (f : G.Free S) :
    check (trace G k).line (keep G k S) (color G k S) := by
  rintro (⟨i,u⟩|w) e j b l r
  · have a : i∈S ∨ u≠head k := of_decide_eq_true e
    have h := (trace G k).weak (show (trace G k).line.atTime (.inl (i,u),false) <
      (trace G k).line.atTime (j,b) from l)
    have t := (trace G k).weak (show (trace G k).line.atTime (j,b) <
      (trace G k).line.atTime (.inl (i,u),true) from r)
    rcases j with ⟨z,v⟩|⟨y',q⟩
    · have eq : i=z := by
        cases b
        · exact (toward k i z u ((Clock.length v).trans (inRange v)) h t).1
        exact (toward k i z u (inRange v) h t).1
      subst z
      intro g
      have eq := (tag k S i).injective (show tag k S i u=tag k S i v from g)
      subst v
      cases b
      · exact lt_irrefl _ l
      exact lt_irrefl _ r
    cases b
    · obtain ⟨rfl,g,z⟩ := toward k i (x G y') u (gap_lt k false) h t
      exact assigned G k S f y' q u a (miss u false g z)
    · obtain ⟨rfl,g,z⟩ := toward k i (y G y') u (gap_lt k q) h t
      intro h
      have eq := (tag k S _).injective
        (show tag k S (y G y') u=tag k S (y G y') (freePin k S (y G y') q) from h)
      have w := miss u q g z
      unfold freePin at eq
      split at eq
      · exact w eq
      next v => exact a.resolve_left v eq
  contradiction

end Layout

end Twin.Direct
