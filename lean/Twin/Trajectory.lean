import Twin.Conflict

namespace Twin.Layout
variable {I V : Type} [Fintype I] {n : ℕ} (D : Layout I V n)

def Walk (r : ℕ) :=
  ∃ f : ℕ → I → V, (∀ t, t < r → D.Valid t (f t)) ∧
    ∀ t, t+1 < r → ∀ i, D.loc t i (f t i) ≤ D.loc (t+1) i (f (t+1) i)

variable [Fintype V] [DecidableEq I]

theorem walk_iff (s : Spec) (many : 1 < Fintype.card I) {r : ℕ} (hr : 0 < r) :
    D.Walk r ↔ Series.Has s D.graph (Fintype.card I) r := by
  constructor
  · rintro ⟨f,v,h⟩
    refine ⟨fun t => D.select t (f t),⟨?_,?_⟩⟩
    · intro t _ t0
      exact ⟨D.size t (f t),free (v t (by omega))⟩
    · intro t _ t0
      exact (D.moves s _ _ _ _).mpr (h t (by omega))
  · rintro ⟨S,q⟩
    have active (t : ℕ) (h : t < r) : ∃ f, D.Valid t f ∧ S t = D.select t f := by
      obtain ⟨c,ok⟩ := q.localSet t (Nat.zero_le _) (by omega)
      exact recover many c ok
    obtain ⟨u,_⟩ := active 0 hr
    have all (t : ℕ) : ∃ f, t < r → D.Valid t f ∧ S t = D.select t f := by
      by_cases e : t < r
      · obtain ⟨f,g⟩ := active _ e
        exact ⟨f,fun _ => g⟩
      exact ⟨u,fun h => (e h).elim⟩
    choose f g using all
    refine ⟨f,fun t h => (g _ h).1,?_⟩
    intro t h
    have a := q.move t (Nat.zero_le _) (by omega)
    rw [(g t (by omega)).2,(g (t+1) h).2] at a
    exact (D.moves s _ _ _ _).mp a

end Twin.Layout
