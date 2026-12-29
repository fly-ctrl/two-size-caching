import Twin.Quotas

namespace Twin.Gap
open Pair

/-- Repeated unit-duration jobs. Starts at column 2, releases at 0 or 2. -/
def shortRow {T : ℕ} (d j : ℕ) (f : Fin T → ℕ) : Bundle T :=
  ⟨f,fun t => ⟨t.val,2,t.val+1,j,d⟩⟩

def all (N : Net) : N.Pick := fun _ => true

theorem short_level {T : ℕ} (d j : ℕ) (f : Fin T → ℕ) (t : Fin T) :
    (shortRow d j f).net.level (all _) t.val = d*f t := by
  let B := shortRow d j f
  have e : B.chosen (all _) t = f t := by
    unfold Bundle.chosen
    rw [show (Finset.univ.filter fun j : Fin (B.num t) => all B.net ⟨t,j⟩ = true) =
         Finset.univ by ext; simp [all],Finset.card_univ,Fintype.card_fin]
    rfl
  change B.net.eval _ _ = _
  rw [B.eval_net, Finset.sum_eq_single t]
  · rw [e]
    simp [B,shortRow]
  · intro u _ g
    have : u.val ≠ t.val := fun h => g (Fin.ext h)
    change (if u.val ≤ t.val ∧ t.val < u.val+1 then d else 0)*_ = _
    rw [if_neg (by omega),zero_mul]
  · simp

def fillNet (s : Spec) {T : ℕ} (j : ℕ) (x y : Fin T → ℕ) :=
  (shortRow s.a j x).net.plus (shortRow s.b j y).net

theorem fill_level (s : Spec) {T : ℕ} (j : ℕ) (x y : Fin T → ℕ) (t : Fin T) :
    (fillNet s j x y).level (all _) t.val = s.a*x t + s.b*y t := by
  unfold fillNet
  rw [Net.level_plus]
  exact congrArg₂ (· + ·) (short_level _ _ x t) (short_level _ _ y t)

structure Flat (N : Net) (s : Spec) (T j : ℕ) : Prop where
  order : N.Ordered s 2 T
  cols : ∀ i, (N.job i).i = 2 ∧ (N.job i).j = j
  span : ∀ i, (N.job i).r - (N.job i).l ≤ s.time (N.job i).d

theorem of_long {s : Spec} {T : ℕ} {N : Net} (h : Straight N s T) : Flat N s T 2 :=
  ⟨h.good.ordered,h.posts,fun i => (h.good.span i).le⟩

theorem Flat.add {s : Spec} {T j : ℕ} {N M : Net}
    (a : Flat N s T j) (b : Flat M s T j) : Flat (N.plus M) s T j where
  order := by
    refine ⟨?_,?_,?_⟩
    · rintro (i|i)
      · exact a.order.bounds i
      · exact b.order.bounds i
    · rintro (i|i)
      · exact a.order.cols i
      · exact b.order.cols i
    · rintro (i|i)
      · exact a.order.sizes i
      · exact b.order.sizes i
  cols := by
    rintro (i|i)
    · exact a.cols i
    · exact b.cols i
  span := by
    rintro (i|i)
    · exact a.span i
    · exact b.span i

theorem small {s : Spec} {T d j : ℕ} (f : Fin T → ℕ) (h : j ≤ 2) (z : s.size d) :
    Flat (shortRow d j f).net s T j where
  order := ⟨fun i => ⟨Nat.zero_le _, Nat.lt_succ_self _,i.1.isLt⟩,
    fun _ => ⟨le_rfl,h⟩,fun _ => z⟩
  cols _ := ⟨rfl,rfl⟩
  span i := by
    have q : 0 < s.time d := by
      rcases z with rfl|rfl
      · rw [s.time_a]; exact s.hx
      · rw [s.time_b]; exact s.hy
    change i.1.val + 1 - i.1.val ≤ s.time d
    omega

theorem flat_fill (s : Spec) {T j : ℕ} (x y : Fin T → ℕ) (h : j ≤ 2) :
    Flat (fillNet s j x y) s T j :=
  (small x h (.inl rfl : s.size s.a)).add (small y h (.inr rfl : s.size s.b))

theorem filler {s : Spec} {T j : ℕ} (h : j ≤ 2) (d : ℕ → ℕ)
    (q : ∀ t < T, Can s (d t)) :
    ∃ M : Net, Flat M s T j ∧ ∀ t < T, M.level (all M) t = d t := by
  have e (t : Fin T) := q t.val t.isLt
  unfold Can at e
  choose x y g using e
  exact ⟨_,flat_fill s x y h,fun t ht =>
    (fill_level s j x y ⟨t,ht⟩).trans (g ⟨t,ht⟩)⟩

end Twin.Gap
