import Twin.Bands

namespace Twin.Band
open RankPath Net Gate
noncomputable section
variable {n k : ℕ} (s : Spec) (A : Fin k ↪o Fin n) (t : ℕ) (M : Finset (Fin n))

theorem state :
    Placed s A A t (t+s.y) (check s n t).net ((check s n t).take (selected A))
      (row A (check s n t)) := by
  refine ⟨?_,distinct A _⟩
  intro i hi
  obtain ⟨z,e,c⟩ := actual _ (chosen A (check s n t) hi)
  refine ⟨limit A _ s (fun _ => s.b_mul_h.le) i,z,c,?_,?_⟩
  · intro _
    rw [e]
    exact le_rfl
  · intro _
    rw [e]
    exact le_rfl

def deficit (s : Spec) := s.a*(s.m-1)

theorem front (i : (first s M t).net.Id)
    (a : (first s M t).take (selected A) i = true) :
    ValidSlot s A A t (finish s t) ((first s M t).net.job i) (row A (first s M t) i) := by
  obtain ⟨z,e,c⟩ := actual _ (chosen A _ a)
  refine ⟨limit A _ s ?_ i,z,c,?_,?_⟩
  · intro v
    have := s.a_short
    by_cases h : v ∈ M <;> simp [first,h]
    omega
  · intro _
    rw [e]; exact le_rfl
  · intro _
    rw [e]; exact le_rfl

theorem rear (i : (last s M t).net.Id)
    (a : (last s M t).take (selected A) i = true) :
    ValidSlot s A A t (finish s t) ((last s M t).net.job i) (row A (last s M t) i) := by
  obtain ⟨z,e,c⟩ := actual _ (chosen A _ a)
  refine ⟨limit A _ s ?_ i,z,c,?_,?_⟩
  · intro v
    by_cases h : v ∈ M <;> simp [last,h]
  · intro _
    rw [e]; exact le_rfl
  · intro _
    rw [e]; exact le_rfl

theorem exchange (i : (first s M t).net.Id) (j : (last s M t).net.Id)
    (a : (first s M t).take (selected A) i = true)
    (b : (last s M t).take (selected A) j = true) :
    Clear ((first s M t).net.job i) ((last s M t).net.job j)
      (row A (first s M t) i) (row A (last s M t) j) := by
  by_cases e : index A i.1 = index A j.1
  · have eq := unique A (chosen _ _ a) (chosen _ _ b) e
    refine Or.inr (Or.inr (Or.inl (Or.inr ⟨?_,?_⟩)))
    · exact congrArg (mid s M t) eq
    · exact (congrArg (fun z : Fin n => z.val+1) eq).le
  exact Or.inl e

def bridge : ℕ × ℕ :=
  if h : (selected A ∩ M).Nonempty then (index A h.choose,deficit s) else (0,0)

theorem returning (h : decide (selected A ∩ M).Nonempty = true) :
    ∃ i : Fin k, A i ∈ M ∧ bridge s A M = (i.val,deficit s) := by
  have g := of_decide_eq_true h
  obtain ⟨e,m⟩ := Finset.mem_inter.mp g.choose_spec
  obtain ⟨i,b,u⟩ := actual _ e
  rw [bridge,dif_pos g,u]
  exact ⟨i,b.symm ▸ m,rfl⟩

theorem fits_back (h : decide (selected A ∩ M).Nonempty = true) :
    ValidSlot s A A t (finish s t) ((back s n t).job ()) (bridge s A M) := by
  obtain ⟨i,_,e⟩ := returning s A M h
  rw [e]
  exact ⟨⟨dvd_mul_right _ _,s.a_short.le⟩,i,rfl,fun _ => Nat.succ_le_succ (A i).isLt.le,
    fun _ => Nat.zero_le _⟩

theorem spare (j : (first s M t).net.Id) (a : (first s M t).take (selected A) j = true)
    (h : decide (selected A ∩ M).Nonempty = true) :
    Clear ((first s M t).net.job j) ((back s n t).job ())
      (row A (first s M t) j) (bridge s A M) := by
  obtain ⟨i,m,e⟩ := returning s A M h
  rw [e]
  by_cases b : index A j.1 = i.val
  · obtain ⟨z,w,r⟩ := actual _ (chosen _ _ a)
    have eq : z = i := Fin.ext (r.symm.trans b)
    subst z
    have mem : j.1 ∈ M := w ▸ m
    refine Or.inr (Or.inl (Or.inl ?_))
    have lt : j.2.val < s.m-1 := by
      have h' := j.2.isLt
      change _ < (if j.1 ∈ M then s.m-1 else s.h) at h'
      rwa [if_pos mem] at h'
    change (if j.1 ∈ M then s.a else s.b)*j.2.val + (if j.1 ∈ M then s.a else s.b) ≤ _
    rw [if_pos mem,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  exact Or.inl b

theorem released (j : (last s M t).net.Id) (a : (last s M t).take (selected A) j = true)
    (h : decide (selected A ∩ M).Nonempty = true) :
    Clear ((last s M t).net.job j) ((back s n t).job ())
      (row A (last s M t) j) (bridge s A M) := by
  obtain ⟨i,m,e⟩ := returning s A M h
  rw [e]
  by_cases b : index A j.1 = i.val
  · obtain ⟨z,w,r⟩ := actual _ (chosen _ _ a)
    have eq : z = i := Fin.ext (r.symm.trans b)
    subst z
    have mem : j.1 ∈ M := w ▸ m
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_,Nat.zero_le _⟩)))
    exact (if_pos mem : mid s M t j.1 = t+s.x).symm
  exact Or.inl b

end
end Twin.Band
