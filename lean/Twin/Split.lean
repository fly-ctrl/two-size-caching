import Twin.Line
import Twin.Graph

namespace Twin.Net

variable (N : Net) (w : ℕ)

def tag (e : N.Id × Bool) :=
  let j := N.job e.1
  if e.2 then 2 * (j.r * (w+1) + j.j) else 2 * (j.l * (w+1) + j.i) + 1

def splitLine : Line N.Id :=
  ⟨Rank.pos (N.tag w) N.num.events, fun i => (N.job i).d⟩

variable {N w} {s : Spec} {T C : ℕ}

/-- Endpoint order needs no assumption on the individual costs or spans. -/
structure Ordered (N : Net) (s : Spec) (w T : ℕ) : Prop where
  bounds : ∀ i, 0 ≤ (N.job i).l ∧ (N.job i).l < (N.job i).r ∧ (N.job i).r ≤ T
  cols : ∀ i, (N.job i).i ≤ w ∧ (N.job i).j ≤ w
  sizes : ∀ i, s.size (N.job i).d

theorem Good.ordered (a : N.Good s w 0 T) : N.Ordered s w T :=
  ⟨a.bounds,a.cols,a.sizes⟩

theorem Ordered.word (a : N.Ordered s w T) : (N.splitLine w).Word s := by
  refine ⟨?_,?_,Rank.inj (N.tag w) N.num.events,a.sizes⟩
  · intro i
    apply Rank.lt (N.tag w) N.num.events
    have g := Rank.radix (b := (N.job i).j) (a.bounds i).2.1
      (Nat.lt_succ_of_le (a.cols i).1)
    rw [Nat.succ_eq_add_one] at g
    simp only [tag, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro e
    have h := Rank.bound (N.tag w) N.num.events e
    rw [Fintype.card_prod,Fintype.card_bool] at h
    exact h

/-- Common cuts in the unsplit and serial orders have the same pairwise test.
A tied right endpoint is processed before any tied left endpoint. -/
theorem Ordered.cross (a : N.Ordered s w T) (i j : N.Id) :
    (N.splitLine w).l i < (N.splitLine w).r j ↔
    (N.job i).l < (N.job j).r ∨
    ((N.job i).l = (N.job j).r ∧ (N.job i).i < (N.job j).j) := by
  have l := Nat.lt_succ_of_le (a.cols i).1
  have h := Nat.lt_succ_of_le (a.cols j).2
  constructor
  · intro cut
    by_contra! g
    have rev : (N.job j).r * (w+1) + (N.job j).j ≤ (N.job i).l * (w+1) + (N.job i).i := by
      by_cases e : (N.job i).l = (N.job j).r
      · rw [e]
        exact Nat.add_le_add_left (g.2 e) _
      exact (Rank.radix (by omega) h).le
    have opp : (N.splitLine w).r j < (N.splitLine w).l i := by
      apply Rank.lt (N.tag w) N.num.events
      simp only [tag, Bool.false_eq_true, ↓reduceIte]
      omega
    omega
  · intro g
    have cmp : (N.job i).l * (w+1) + (N.job i).i < (N.job j).r * (w+1) + (N.job j).j := by
      rcases g with d | ⟨d,c⟩
      · exact Rank.radix d l
      rw [d]
      exact Nat.add_lt_add_left c _
    apply Rank.lt (N.tag w) N.num.events
    simp only [tag, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Weighted version, also useful for fractional certificates. -/
theorem Ordered.split_weights {R : Type} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {C : R} (a : N.Ordered s w T) (f : N.Id → R) (hf : ∀ i, 0 ≤ f i) (hc : 0 ≤ C) :
    (∀ t r, (∑ i, if visible (N.job i) t r then f i else 0) ≤ C) ↔
    (∀ u, (∑ i, if (N.splitLine w).active u i then f i else 0) ≤ C) := by
  constructor
  · intro h u
    let A := Finset.univ.filter fun i => (N.splitLine w).active u i
    by_cases b : A.Nonempty
    · obtain ⟨j,hj,mx⟩ := Finset.exists_max_image A (fun i =>
        (N.job i).l * (w+1) + (N.job i).i) b
      obtain ⟨lj,_⟩ := (Finset.mem_filter.mp hj).2
      apply le_trans _ (h (N.job j).l (N.job j).i)
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (N.splitLine w).active u i
      · have post := (a.cross j i).mp (lt_of_le_of_lt lj hi.2)
        specialize mx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
        have pre : (N.job i).l < (N.job j).l ∨
            (N.job i).l = (N.job j).l ∧ (N.job i).i ≤ (N.job j).i := by
          rcases lt_trichotomy (N.job i).l (N.job j).l with q|q|q
          · exact Or.inl q
          · rw [q] at mx
            exact Or.inr ⟨q,Nat.le_of_add_le_add_left mx⟩
          · have lt := Rank.radix (b := (N.job i).i) q (Nat.lt_succ_of_le (a.cols j).1)
            exact (not_lt.mpr mx lt).elim
        rw [if_pos hi, if_pos (show visible (N.job i) (N.job j).l (N.job j).i from
          ⟨pre,by omega⟩)]
      · rw [if_neg hi]
        split
        · exact hf i
        · exact le_rfl
    · have g : ∀ i, ¬ (N.splitLine w).active u i :=
        fun i hi => b ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
      simpa [g] using hc
  · intro h t r
    let A := Finset.univ.filter fun i => visible (N.job i) t r
    by_cases b : A.Nonempty
    · obtain ⟨j,hj,mx⟩ := Finset.exists_max_image A (N.splitLine w).l b
      have lj := ((Finset.mem_filter.mp hj).2).1
      apply le_trans _ (h ((N.splitLine w).l j))
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : visible (N.job i) t r
      · have post := hi.2
        have g : (N.splitLine w).active ((N.splitLine w).l j) i :=
          ⟨mx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩), (a.cross j i).mpr (by omega)⟩
        rw [if_pos hi, if_pos g]
      · rw [if_neg hi]
        split
        · exact hf i
        · exact le_rfl
    · have g : ∀ i, ¬ visible (N.job i) t r :=
        fun i hi => b ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
      simpa [g] using hc

theorem Ordered.split_fit (a : N.Ordered s w T) (p : N.Pick) :
    N.Fits p C ↔ (N.splitLine w).Fits p C := by
  have h := a.split_weights (C := C) (fun i => if p i then (N.job i).d else 0)
    (fun _ => Nat.zero_le _) (Nat.zero_le _)
  unfold Fits load eval Line.Fits Line.useAt
  have swap (b : Bool) (q : Prop) [Decidable q] (d : ℕ) :
      (if b then (if q then d else 0) else 0) =
      (if q then (if b then d else 0) else 0) := by cases b <;> simp
  simp only [swap]
  exact h

theorem Good.word (a : N.Good s w 0 T) : (N.splitLine w).Word s := a.ordered.word

theorem Good.split_weights {R : Type} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {C : R} (a : N.Good s w 0 T) (f : N.Id → R) (hf : ∀ i, 0 ≤ f i) (hc : 0 ≤ C) :
    (∀ t r, (∑ i, if visible (N.job i) t r then f i else 0) ≤ C) ↔
    (∀ u, (∑ i, if (N.splitLine w).active u i then f i else 0) ≤ C) :=
  a.ordered.split_weights f hf hc

theorem Good.split_fit (a : N.Good s w 0 T) (p : N.Pick) :
    N.Fits p C ↔ (N.splitLine w).Fits p C := a.ordered.split_fit p

end Twin.Net

namespace Twin.Reduction
variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

def path := (net s G k).splitLine (n+1)

theorem word : (path s G k).Word s := (valid s G k).word

theorem graph_path :
    G.Independent k ↔ (path s G k).PathYes s (cap s k) (target s G k) := by
  rw [graph_net]
  unfold Line.PathYes
  apply exists_congr
  intro p
  rw [(valid s G k).split_fit]
  rfl

end Twin.Reduction
