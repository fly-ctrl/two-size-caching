import Twin.Mirrors

namespace Twin.Chain
variable {v k : ℕ} {C : Chain k v} {s : Spec} {r : ℕ}

theorem recover (hr : 0 < r) (h : (C.layout s r).Walk r) : C.Clique r := by
  obtain ⟨f,a,go⟩ := h
  let X := fun u i => f (min u (r-1)) ((i,parity u),false)
  have atLayer (t : ℕ) (ht : t < r) (u : ℕ) (lo : t ≤ u) (hi : u ≤ t+1) (i : Fin k) :
      X u i = f t ((i,parity u),false) := by
    rcases (show u = t ∨ u = t+1 by omega) with e|e
    · subst u
      simp [X,min_eq_left (by omega : t ≤ r-1)]
    · subst u
      by_cases last : t+1 = r
      · have h : min (t+1) (r-1) = t := by omega
        simp only [X,h]
      · have h : t+1 < r := by omega
        have m : min (t+1) (r-1) = t+1 := by omega
        simp only [X,m]
        exact (fixed h (a t ht) (a (t+1) h) (go t h) i).symm
  refine ⟨X,?_,?_⟩
  · intro u hu i
    let t := min u (r-1)
    have ht : t < r := by unfold t; omega
    have eq := activate (show t ≤ u from min_le_left _ _) (show u ≤ t+1 by unfold t; omega)
    have m := (both (a t ht) (i,parity u)).1
    exact ⟨m.1.trans eq,m.2⟩
  · intro t ht u u1 u2 w w1 w2 i j diff
    have ne : (i,parity u) ≠ (j,parity w) := by
      intro eq
      have col : i = j := congrArg Prod.fst eq
      have layer : u = w :=
        (activate u1 u2).symm.trans ((congrArg (bank t) (congrArg Prod.snd eq)).trans
          (activate w1 w2))
      exact diff (Prod.ext layer col)
    rw [atLayer t ht u u1 u2,atLayer t ht w w1 w2]
    have b := pair (a t ht) ((i,parity u),false) ((j,parity w),false)
      (fun e => ne (congrArg Prod.fst e))
    simpa only [if_neg ne] using b.2.2

theorem reduction (C : Chain k v) (s : Spec) (hk : 0 < k) (hr : 0 < r) :
    C.Clique r ↔ Series.Has s (C.layout s r).graph (4*k) r := by
  have many : 1 < Fintype.card (Slot k) := by rw [slot_count]; omega
  have eq := (C.layout s r).walk_iff s many hr
  rw [slot_count] at eq
  exact (Iff.intro (realize s) (recover hr)).trans eq

end Twin.Chain
