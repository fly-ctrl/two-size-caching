import Twin.Linear

/-! Column-wise evaluation of the LP certificate and its tight rows. -/
namespace Twin.Net
noncomputable section
variable {n w T : ℕ} (N : Net) (p : N.Pick) (f : N.Id → ℝ)

def supported := ∀ i, p i ≠ true → f i = 0

def col (t c : ℕ) :=
  ∑ i, if (N.job i).i = c ∧ (N.job i).l ≤ t ∧ t < (N.job i).r then f i else 0

def slice (t r : ℕ) (v : Fin n) :=
  if v.val < r then N.col f t (v.val+1)
  else if t = 0 then 0 else N.col f (t-1) (v.val+1)

def ticket (s : Spec) (S : Finset (Fin n)) (i : N.Id) : ℝ :=
  if p i = true ∧ ∃ v ∈ S, (N.job i).i = v.val+1 then s.a else 0

variable {N p f} {s : Spec}

theorem ticket_support (S : Finset (Fin n)) : N.supported p (N.ticket p s S) := by
  intro i h
  simp [ticket,h]

theorem Good.ticket_box (a : N.Good s w 0 T) (S : Finset (Fin n)) :
    (N.splitLine w).box (N.ticket p s S) := by
  intro i
  have h : s.a ≤ (N.splitLine w).size i := by
    change s.a ≤ (N.job i).d
    rcases a.sizes i with e|e
    · exact e.ge
    · rw [e]; exact s.hab.le
  unfold ticket
  split
  · exact ⟨by positivity, Nat.cast_le.mpr h⟩
  exact ⟨le_rfl, by positivity⟩

theorem Tracks.section_sum (q : N.Tracks p n 0 T) (hf : N.supported p f) (t r : ℕ) :
    N.amount f t r = ∑ v : Fin n, N.slice f t r v := by
  let B := fun (v : Fin n) (i : N.Id) =>
    if (N.job i).i = v.val+1 ∧ visible (N.job i) t r then f i else 0
  have byJob (i : N.Id) : (if visible (N.job i) t r then f i else 0) = ∑ v, B v i := by
    by_cases a : p i = true
    · obtain ⟨_,l,h⟩ := q.straight i a
      let v : Fin n := ⟨(N.job i).i-1, by omega⟩
      have ev : (N.job i).i = v.val+1 := by dsimp [v]; omega
      rw [Finset.sum_eq_single v]
      · simp only [B, ev, true_and]
      · intro j _ hj
        have z : (N.job i).i ≠ j.val+1 := by omega
        simp [B,z]
      · simp
    · simp [B,hf i a]
  have byCol (v : Fin n) : (∑ i, B v i) = N.slice f t r v := by
    have ev (i : N.Id) (a : p i = true) (b : (N.job i).i = v.val+1) :
        (N.job i).j = v.val+1 := (q.straight i a).1.trans b
    unfold slice
    split
    · next h =>
        apply Finset.sum_congr rfl
        intro i _
        by_cases a : p i = true
        · have j := ev i a
          have e : ((N.job i).i = v.val+1 ∧ visible (N.job i) t r) ↔
              ((N.job i).i = v.val+1 ∧ (N.job i).l ≤ t ∧ t < (N.job i).r) := by
            unfold visible
            grind
          simp [B,e]
        simp [B,hf i a]
    · next h =>
        split
        · next g =>
            apply Finset.sum_eq_zero
            intro i _
            have e : ¬ ((N.job i).i = v.val+1 ∧ visible (N.job i) t r) := by
              unfold visible
              omega
            simp [B,e]
        · next g =>
            apply Finset.sum_congr rfl
            intro i _
            by_cases a : p i = true
            · have j := ev i a
              have e : ((N.job i).i = v.val+1 ∧ visible (N.job i) t r) ↔
                  ((N.job i).i = v.val+1 ∧ (N.job i).l ≤ t-1 ∧ t-1 < (N.job i).r) := by
                unfold visible
                grind
              simp [B,e]
            simp [B,hf i a]
  unfold amount
  simp_rw [byJob]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => byCol v

theorem Tracks.isolate (q : N.Tracks p n 0 T) (hf : N.supported p f)
    (v : Fin n) {t : ℕ} (ht : t < T) {i : N.Id} (e : N.onTrack p (v.val+1) t i) :
    N.col f t (v.val+1) = f i := by
  obtain ⟨j,_,uniq⟩ := q.one v t (Nat.zero_le _) ht
  unfold col
  rw [Finset.sum_eq_single i]
  · exact if_pos e.2
  · intro k _ hk
    split
    · next h =>
        apply hf
        intro g
        exact hk ((uniq k ⟨g,h⟩).trans (uniq i e).symm)
    · rfl
  · simp

theorem Tracks.column (q : N.Tracks p n 0 T) (s : Spec) (S : Finset (Fin n))
    (v : Fin n) {t : ℕ} (ht : t < T) :
    N.col (N.ticket p s S) t (v.val+1) = if v ∈ S then (s.a:ℝ) else 0 := by
  obtain ⟨i,e,_⟩ := q.one v t (Nat.zero_le _) ht
  rw [q.isolate (ticket_support S) v ht e]
  have eq : (∃ u ∈ S, (N.job i).i = u.val+1) ↔ v ∈ S := by
    constructor
    · rintro ⟨u,h,eq⟩
      have ev : v = u := Fin.ext (Nat.succ.inj (e.2.1.symm.trans eq))
      exact ev.symm ▸ h
    exact fun h => ⟨v,h,e.2.1⟩
  simp [ticket,e.1,eq]

theorem ticket_sum (s : Spec) (S : Finset (Fin n)) :
    (∑ v : Fin n, if v ∈ S then (s.a:ℝ) else 0) = (S.card:ℝ) * s.a := by simp

theorem Tracks.full (q : N.Tracks p n 0 T) (s : Spec) (S : Finset (Fin n))
    {t r : ℕ} (ht : t < T) (hr : 0 < t ∨ n ≤ r) :
    N.amount (N.ticket p s S) t r = (S.card:ℝ) * s.a := by
  rw [q.section_sum (ticket_support S), ← ticket_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold slice
  split
  · exact q.column s S v ht
  · next h =>
      rw [if_neg (by omega)]
      exact q.column s S v (by omega)

theorem Tracks.feasible (q : N.Tracks p n 0 T) (a : N.Good s w 0 T)
    (S : Finset (Fin n)) : (N.splitLine w).LP (S.card*s.a) (N.ticket p s S) := by
  refine a.lp.mpr ⟨a.ticket_box S,?_⟩
  intro t r
  rw [q.section_sum (ticket_support S), Nat.cast_mul, ← ticket_sum]
  have off (u c : ℕ) (h : T ≤ u) : N.col (N.ticket p s S) u c = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := a.bounds i
    exact if_neg (by omega)
  have le (u : ℕ) (v : Fin n) : N.col (N.ticket p s S) u (v.val+1) ≤
      if v ∈ S then (s.a:ℝ) else 0 := by
    by_cases h : u < T
    · exact (q.column s S v h).le
    rw [off _ _ (le_of_not_gt h)]
    split <;> simp
  apply Finset.sum_le_sum
  intro v _
  unfold slice
  split
  · exact le _ v
  split
  · split <;> simp
  exact le _ v

end
end Twin.Net
