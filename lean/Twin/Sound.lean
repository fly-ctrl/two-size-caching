import Twin.Gate

/-! Necessity, derived directly from the selected jobs of the two-stage test. -/
namespace Twin.Gate
open Row
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)

theorem part_join (V : Row n) (r : ℕ) (h : s.x ≠ s.y) :
    part s M t V (t+s.x) r + part s M t V (t+s.y) r = pre V r := by
  unfold part pre
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases g : v ∈ M <;> simp [mid, g, h, h.symm]

theorem part_same (V : Row n) (r : ℕ) (h : s.x = s.y) :
    part s M t V (t+s.x) r = pre V r := by
  simp [part, mid, h, pre]

variable {s M t} {C : ℕ} {p : (net s M t).Pick}

theorem relay (q : (net s M t).Packed p C t (finish s t)) (r : ℕ) :
    pre (w s M t p) r ≤ pre (z s M t p) r + δ s M t p := by
  have hx := s.hx
  have hy := s.hy
  have bx := q.bal (t+s.x) (by omega) (by unfold finish; omega) r
  rw [starts_mid _ _ _ _ (by omega), stops_mid _ _ _ _ (by unfold finish; omega),
      if_pos rfl] at bx
  by_cases h : s.x = s.y
  · rw [part_same s M t _ _ h, part_same s M t _ _ h] at bx
    exact bx
  have by' := q.bal (t+s.y) (by omega) (by unfold finish; omega) r
  rw [starts_mid _ _ _ _ (by omega), stops_mid _ _ _ _ (by unfold finish; omega),
      if_neg (by omega), Nat.add_zero] at by'
  rw [← part_join s M t _ r h, ← part_join s M t _ r h]
  omega

structure Pass (s : Spec) (C t : ℕ) (M : Finset (Fin n)) (V U : Row n) : Prop where
  before : State s C V
  after : State s C U
  actual : ∃ p : (net s M t).Pick, (net s M t).Packed p C t (finish s t) ∧
    (∀ r, (net s M t).starts p t r ≤ pre V r) ∧
    (∀ r, pre U r ≤ (net s M t).stops p (finish s t) r)

variable {V U : Row n}

theorem Pass.mono (g : Pass s C t M V U) : below V U := by
  obtain ⟨p,q,l,h⟩ := g.actual
  intro r
  specialize l r
  specialize h r
  rw [starts_in] at l
  rw [stops_out] at h
  have := relay q r
  have := delta_le s M t p
  exact Row.round (pre_dvd g.after.step r) (pre_dvd g.before.step r) (by omega) s.hab

theorem Pass.filter (g : Pass s C t ∅ V V) : ∀ v, s.a ∣ V v := by
  obtain ⟨p,q,l,h⟩ := g.actual
  have hd : ∀ v, s.b ∣ z s ∅ t p v :=
    fun v => (ordinary s ∅ t p (v:=v) (by simp)).1
  have hz := q.full t le_rfl (pos s t)
  rw [level_in] at hz
  have dv : s.b ∣ ∑ v, z s ∅ t p v := Finset.dvd_sum (fun v _ => hd v)
  have dc : s.b ∣ C := g.before.total ▸ (Finset.dvd_sum fun v _ => g.before.step v)
  have := delta_le s ∅ t p
  have le := Row.round dc dv (show C ≤ (∑ v, z s ∅ t p v) + s.a by omega) s.hab
  have eq : V = w s ∅ t p := by
    apply pre_ext
    intro r
    specialize l r
    specialize h r
    rw [starts_in] at l
    rw [stops_out] at h
    have := relay q r
    omega
  rw [eq]
  exact fun v => (ordinary s ∅ t p (v:=v) (by simp)).2

/-- The integer discrepancy cannot fall on an unmarked column. -/
theorem keep_gap {x y a b : ℕ} (h : b ∣ x) (g : b ∣ y) (ha : a < b)
    {S Z : ℕ} (old : Z + a ≤ S) (now : Z + y ≤ S + x) (cap : S ≤ Z + a) :
    Z + y + a ≤ S + x := by
  have := Row.round g h (by omega) ha
  omega

theorem Pass.exclude {i j : Fin n} (ij : i < j) (g : Pass s C t {i,j} V V)
    (hi : V i = s.L) (hj : V j = s.L) : False := by
  obtain ⟨p,q,l,h⟩ := g.actual
  let Z := z s {i,j} t p
  have gap (r : ℕ) : pre Z r ≤ pre V r ∧ pre V r ≤ pre Z r + s.a := by
    specialize l r
    specialize h r
    rw [starts_in] at l
    rw [stops_out] at h
    have := relay q r
    have := delta_le s {i,j} t p
    unfold Z
    omega
  have low (r : ℕ) (hr : i.val+1 ≤ r) (gr : r ≤ j.val) : pre Z r + s.a ≤ pre V r := by
    induction r, hr using Nat.le_induction with
    | base =>
      rw [pre_step, pre_step]
      have zi : Z i + s.a ≤ s.L := marked s {i,j} t p (by simp)
      have := gap i.val
      omega
    | succ r hr ih =>
      let v : Fin n := ⟨r, by omega⟩
      have hn : v ∉ ({i,j} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hv : v.val = r := rfl
        omega
      have hz : s.b ∣ Z v := (ordinary s {i,j} t p hn).1
      have now := (gap (v.val+1)).1
      rw [pre_step, pre_step] at now
      change pre Z (v.val+1) + s.a ≤ pre V (v.val+1)
      rw [pre_step, pre_step]
      exact keep_gap (g.before.step v) hz s.hab (ih (by omega)) now (gap r).2
  have hlow := low j.val ij le_rfl
  have zj : Z j + s.a ≤ s.L := marked s {i,j} t p (by simp)
  have e := (gap (j.val+1)).2
  rw [pre_step, pre_step] at e
  have := s.ha
  omega

end Twin.Gate
