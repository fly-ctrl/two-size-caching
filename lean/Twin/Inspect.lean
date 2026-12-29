import Twin.Schedule

namespace Twin.Calendar
open Net
variable {n C u : ℕ} {s : Spec} {M : Finset (Fin n)} {A : Tests n} {H : ℕ → Log}

abbrev fullTest (s : Spec) (u : ℕ) (M : Finset (Fin n)) (A : Tests n) :=
  (cycle s u M).plus (build s (nextDate s u M) A)

theorem inspect_events (r t : ℕ) (d : t ≤ nextDate s u M+s.y)
    (h : 0 < offer (fullTest s u M A) r t) :
    M ≠ ∅ ∧ t = doneAt s (u+pause s) (n-r)+s.x ∧
    t+holdLen s ≤ nextDate s u M ∧ offer (fullTest s u M A) r t = s.a := by
  rw [fullTest,offer_plus,initial_none _ _ _ _ _ d,add_zero] at h ⊢
  exact cycle_events _ _ _ r t h

theorem inspect_moves (s : Spec) (u : ℕ) (M : Finset (Fin n)) (A : Tests n) (r : ℕ) :
    Moves s (fullTest s u M A) r u (u+pause s) (nextDate s u M+s.y) := by
  unfold Moves
  by_cases e : ∀ j, u < j → j ≤ nextDate s u M+s.y → offer (fullTest s u M A) r j=0
  · exact Or.inl e
  push Not at e
  obtain ⟨t,l,h,a⟩ := e
  obtain ⟨_,eq,k,g⟩ := inspect_events r t h (Nat.pos_of_ne_zero a)
  have := done_pos s (u+pause s) (n-r)
  have := hold_len s
  refine Or.inr ⟨t,by omega,by omega,g.le,?_⟩
  intro j _ hj ne
  by_contra! w
  have := (inspect_events r j hj (Nat.pos_of_ne_zero w)).2.1
  omega

theorem inspect_sample (p : (fullTest s u M A).Pick)
    (h : (fullTest s u M A).level p (u+pause s) = C) :
    ∃ Z, Sample s C M Z ∧ ∀ i : Fin n, sums Z i = front (fullTest s u M A) p
      (i.val+1) (u+pause s) := by
  have a := (schedule s (nextDate s u M) A).good
  have b := (rest_block (n:=n) s u).good
  have l := next_lt s u M
  erw [level_plus,a.off _ _ (.inl l),add_zero,level_plus,b.off _ _ (.inr le_rfl),zero_add] at h
  obtain ⟨Z,q,f⟩ := stair_read s M (u+pause s) (hops_le M) _ C h
  refine ⟨Z,q,fun i => ?_⟩
  erw [front_plus,no_front a _ _ (.inl l),add_zero,front_plus,
    no_front b _ _ (.inr le_rfl),zero_add]
  exact f i

theorem inspect_point {p : (build s u A).Pick}
    (x : Observed s n C (build s u A) p H u (dates s u A)) :
    Point s C (read n H (u+s.y)) := by
  have := pause_len s
  have := dates_bound s u A
  exact x.point (by omega) (by omega) (initial_div _ _ _ p)

theorem inspect {p : (fullTest s u M A).Pick}
    (x : Observed s n C (fullTest s u M A) p H u (dates s (nextDate s u M) A)) :
    Check s C M (read n H (u+s.y)) (read n H (nextDate s u M+s.y)) ∧
      Observed s n C (build s (nextDate s u M) A) (p ∘ Sum.inr) H
        (nextDate s u M) (dates s (nextDate s u M) A) := by
  have a := cycle_block s u M
  have y := x.last a.good a.pos.le le_rfl
  have := pause_len s
  have := dates_bound s (nextDate s u M) A
  have := next_lt s u M
  have f := inspect_point (A:=M::A) (p:=p) x
  refine ⟨x.sample (z:=u+pause s) (by omega) (by omega) (by omega) f (inspect_point y)
    (fun r _ _ => inspect_moves s u M A r) ?_ (inspect_sample p),y⟩
  intro e r _ _ t _ h
  by_contra! k
  exact (inspect_events r t h (Nat.pos_of_ne_zero k)).1 e

theorem visits {p : (build s u A).Pick}
    (x : Observed s n C (build s u A) p H u (dates s u A)) :
    ∃ Y, Visits s C A (read n H (u+s.y)) Y := by
  induction A generalizing u with
  | nil => exact ⟨_,.nil (inspect_point x)⟩
  | cons M A ih =>
    obtain ⟨a,y⟩ := inspect (M:=M) (A:=A) (p:=p) x
    obtain ⟨Y,b⟩ := ih y
    exact ⟨Y,.cons a b⟩

end Twin.Calendar
