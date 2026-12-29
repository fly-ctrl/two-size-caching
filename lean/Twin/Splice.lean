import Twin.Sharp

namespace Twin.Net
noncomputable section

/-- Shift dates, preserving every identity, endpoint column and size. -/
def delay (M : Net) (T : ℕ) : Net where
  Id := M.Id
  num := M.num
  job i := {M.job i with l := T + (M.job i).l, r := T + (M.job i).r}

def splice (N M : Net) (T : ℕ) := N.plus (M.delay T)
def append {N M : Net} (T : ℕ) (p : N.Pick) (q : M.Pick) :
    (splice N M T).Pick := Sum.elim p q

variable {N M : Net} {T U w C : ℕ} {s : Spec}
variable (a : N.Ordered s 2 T) (b : M.Ordered s w U) (hw : 2 ≤ w)

include a b hw in
theorem splice_order : (splice N M T).Ordered s w (T+U) := by
  constructor
  · rintro (i | j)
    · have h := a.bounds i
      change 0 ≤ (N.job i).l ∧ _ ∧ (N.job i).r ≤ T+U
      exact ⟨h.1,h.2.1,by omega⟩
    · have h := b.bounds j
      exact ⟨Nat.zero_le _,Nat.add_lt_add_left h.2.1 T,Nat.add_le_add_left h.2.2 T⟩
  · rintro (i | j)
    · exact ⟨(a.cols i).1.trans hw,(a.cols i).2.trans hw⟩
    · exact b.cols j
  · rintro (i | j)
    · exact a.sizes i
    · exact b.sizes j

variable (f : (splice N M T).Id → ℝ)

theorem before_splice (t r : ℕ) (h : t < T) :
    (splice N M T).amount f t r = N.amount (f ∘ Sum.inl) t r := by
  unfold amount splice plus
  rw [Fintype.sum_sum_type]
  refine (add_eq_left.mpr ?_).trans rfl
  apply Finset.sum_eq_zero
  intro j _
  have off : ¬ visible ((M.delay T).job j) t r := by
    simp only [visible,delay]; omega
  exact if_neg off

theorem after_splice (u r : ℕ) :
    (splice N M T).amount f (T+u) r =
      N.amount (f ∘ Sum.inl) (T+u) r + M.amount (f ∘ Sum.inr) u r := by
  unfold amount splice plus
  rw [Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have eq : visible ((M.delay T).job j) (T+u) r ↔ visible (M.job j) u r := by
    simp only [visible,delay]; omega
  change (if visible ((M.delay T).job j) (T+u) r then f (Sum.inr j) else 0) =
    (if visible (M.job j) u r then f (Sum.inr j) else 0)
  simp only [eq]

include a in
theorem tail_zero (x : N.Id → ℝ) {t r : ℕ} (h : T < t ∨ T ≤ t ∧ 2 ≤ r) :
    N.amount x t r = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have e := a.bounds i
  have y := a.cols i
  exact if_neg (by unfold visible; omega)

theorem amount_pos {N : Net} (x : N.Id → ℝ) (h : ∀ i, 0 ≤ x i) (u r) :
    0 ≤ N.amount x u r := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact h i
  · rfl

include a b hw in
theorem splice_lp :
    ((N.splice M T).splitLine w).LP C f ↔
    (N.splitLine 2).LP C (f ∘ Sum.inl) ∧
    (M.splitLine w).LP C (f ∘ Sum.inr) ∧
    ∀ r < 2, N.amount (f ∘ Sum.inl) T r + M.amount (f ∘ Sum.inr) 0 r ≤ C := by
  rw [(splice_order a b hw).lp,a.lp,b.lp]
  constructor
  · rintro ⟨z,q⟩
    refine ⟨⟨fun i => z (.inl i),?_⟩,⟨fun j => z (.inr j),?_⟩,?_⟩
    · intro t r
      rcases lt_trichotomy t T with h|rfl|h
      · rw [← before_splice f t r h]
        exact q t r
      · specialize q (t+0) r
        rw [after_splice] at q
        exact (le_add_of_nonneg_right
          (amount_pos (N:=M) (f ∘ Sum.inr) (fun i => (z (.inr i)).1) 0 r)).trans q
      rw [tail_zero a _ (Or.inl h)]
      exact Nat.cast_nonneg _
    · intro u r
      specialize q (T+u) r
      rw [after_splice] at q
      exact (le_add_of_nonneg_left
        (amount_pos (N:=N) (f ∘ Sum.inl) (fun i => (z (.inl i)).1) (T+u) r)).trans q
    · intro r _
      specialize q (T+0) r
      rwa [after_splice] at q
  · rintro ⟨⟨x,p⟩,⟨y,q⟩,z⟩
    constructor
    · rintro (i|j)
      · exact x i
      · exact y j
    · intro t r
      by_cases g : t < T
      · rw [before_splice f t r g]
        exact p _ _
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt g)
      rw [after_splice]
      by_cases h : u = 0 ∧ r < 2
      · obtain ⟨rfl,e⟩ := h
        exact z r e
      rw [tail_zero a _ (by omega), zero_add]
      exact q u r

theorem splice_profit (s : Spec) (w : ℕ) :
    ((N.splice M T).splitLine w).profit s f =
       (N.splitLine 2).profit s (f ∘ Sum.inl) + (M.splitLine w).profit s (f ∘ Sum.inr) := by
  unfold Line.profit splice plus
  rw [Fintype.sum_sum_type]
  rfl

theorem splice_value (T w : ℕ) (s : Spec) (p : (N.splice M T).Pick) :
    ((N.splice M T).splitLine w).value s p =
        N.gain s (p ∘ Sum.inl) + M.gain s (p ∘ Sum.inr) :=
  Net.eval_plus (N:=N) (M:=M.delay T) p (fun e => s.fee e.d)

end
end Twin.Net
