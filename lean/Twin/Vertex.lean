import Twin.Section

/-!
Every inner column cut is tight. In a midpoint decomposition, moving across
one such column preserves the amount of its unique active job. An anchor of
full size fixes that amount on the whole track.
-/
namespace Twin.Net
noncomputable section

variable {N : Net} {n w T C : ℕ} {p : N.Pick} {f g h : N.Id → ℝ} {s : Spec}

theorem Tracks.step (q : N.Tracks p n 0 T) (hg : N.supported p g)
    (v : Fin n) (t : ℕ) :
    N.amount g (t+1) v.val + N.col g (t+1) (v.val+1) =
    N.amount g (t+1) (v.val+1) + N.col g t (v.val+1) := by
  have add (u : ℕ) : N.col g u (v.val+1) =
      ∑ j : Fin n, if j = v then N.col g u (j.val+1) else 0 := by simp
  rw [q.section_sum hg, q.section_sum hg, add (t+1), add t,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = v
  · subst j
    simp [slice,add_comm]
  have ne : j.val ≠ v.val := fun he => e (Fin.ext he)
  have iff : j.val < v.val+1 ↔ j.val < v.val := by omega
  simp [slice,e,iff]

theorem amount_mid (m : ∀ i, g i + h i = f i + f i) (u r : ℕ) :
    N.amount g u r + N.amount h u r = N.amount f u r + N.amount f u r := by
  unfold amount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact m i
  · rfl

theorem Tracks.pinned (q : N.Tracks p n 0 T) (a : N.Good s w 0 T)
    (S : Finset (Fin n)) (lg : (N.splitLine w).LP (S.card*s.a) g)
    (lh : (N.splitLine w).LP (S.card*s.a) h)
    (m : ∀ i, g i + h i = N.ticket p s S i + N.ticket p s S i)
    {t : ℕ} (ht : 0 < t) (et : t < T) (r : ℕ) :
    N.amount g t r = (S.card:ℝ) * s.a := by
  have hg := (a.lp.mp lg).2 t r
  have hh := (a.lp.mp lh).2 t r
  rw [Nat.cast_mul] at hg hh
  have eq := amount_mid (N:=N) m t r
  rw [q.full s S et (.inl ht)] at eq
  linarith

theorem Tracks.vertex (q : N.Tracks p n 0 T) (a : N.Good s w 0 T)
    (anchors : N.Anchor p n s) (S : Finset (Fin n)) :
    Line.Vertex ((N.splitLine w).LP (S.card*s.a)) (N.ticket p s S) := by
  refine ⟨q.feasible a S, ?_⟩
  intro g h lg lh m
  have van (i : N.Id) (z : N.ticket p s S i = 0) : g i = 0 := by
    have ng := (lg.1 i).1
    have nh := (lh.1 i).1
    have eq := m i
    rw [z] at eq
    linarith
  have hg : N.supported p g := fun i e => van i (ticket_support S i e)
  have same (v : Fin n) (t : ℕ) (lt : t < T) :
      N.col g t (v.val+1) = N.col g 0 (v.val+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have d := q.step hg v t
      have e := q.pinned a S lg lh m (Nat.succ_pos t) lt
      rw [e, e] at d
      exact (add_left_cancel d).trans (ih (by omega))
  funext i
  by_cases z : N.ticket p s S i = 0
  · exact (van i z).trans z.symm
  have e : p i = true ∧ ∃ v ∈ S, (N.job i).i = v.val+1 := by
    by_contra x
    exact z (if_neg x)
  obtain ⟨qv,⟨v,hv,hcol⟩⟩ := e
  obtain ⟨j,pj,jc,js⟩ := anchors v
  have ti : N.ticket p s S i = s.a := if_pos ⟨qv,v,hv,hcol⟩
  have tj : N.ticket p s S j = s.a := if_pos ⟨pj,v,hv,jc⟩
  have sz : (N.splitLine w).size j = s.a := js
  have jval : g j = s.a := by
    have ng := (lg.1 j).2
    have nh := (lh.1 j).2
    have mj := m j
    rw [sz] at ng nh
    rw [tj] at mj
    linarith
  have pin (k : N.Id) (pk : p k = true) (c : (N.job k).i = v.val+1) :
      g k = N.col g 0 (v.val+1) := by
    obtain ⟨_,lo,hi⟩ := a.bounds k
    have lk := lo.trans_le hi
    have tr : N.onTrack p (v.val+1) (N.job k).l k := ⟨pk,c,le_rfl,lo⟩
    exact (q.isolate hg v lk tr).symm.trans (same v _ lk)
  rw [ti, ← jval, pin i qv hcol, pin j pj jc]

theorem Tracks.optimum (q : N.Tracks p n 0 T) (a : N.Good s w 0 T) (hw : n ≤ w)
    (anchors : N.Anchor p n s) (S : Finset (Fin n)) (hc : S.card*s.a = C)
    {Z : ℕ} (hz : s.scale * Z = T*C) :
    (N.splitLine w).opt s ((N.splitLine w).LP C) Z (N.ticket p s S) := by
  refine ⟨hc ▸ q.vertex a anchors S, ?_, fun _ h => a.lp_upper hz h⟩
  apply mul_left_cancel₀ (show (s.scale:ℝ) ≠ 0 from (Nat.cast_pos.mpr s.scale_pos).ne')
  rw [a.lp_area]
  have e (t : ℕ) (ht : t ∈ Finset.range T) : N.across (N.ticket p s S) t = (C:ℝ) := by
    rw [← a.last_amount, q.full s S (Finset.mem_range.mp ht) (.inr hw), ← Nat.cast_mul, hc]
  calc
    _ = ∑ _ ∈ Finset.range T, (C:ℝ) := Finset.sum_congr rfl e
    _ = _ := by simpa using congrArg (Nat.cast : ℕ → ℝ) hz.symm

end
end Twin.Net
