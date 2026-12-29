import Twin.Fillers

namespace Twin.Net

theorem load_plus {N M : Net} (p : (N.plus M).Pick) (t r : ℕ) :
    (N.plus M).load p t r = N.load (p ∘ Sum.inl) t r + M.load (p ∘ Sum.inr) t r :=
  eval_plus p _

end Twin.Net

namespace Twin.Gap
open Pair

theorem Flat.exit {s : Spec} {T j : ℕ} {N : Net} (a : Flat N s T j)
    (p : N.Pick) (time : 0 < T) (r : ℕ) :
    N.load p T r = if r < j then N.level p (T-1) else 0 := by
  rw [Net.load,Net.level,Net.eval,Net.eval]
  by_cases v : r < j
  · rw [if_pos v]
    apply Finset.sum_congr rfl
    intro i _
    have h := a.order.bounds i
    have g := a.cols i
    have e : Net.visible (N.job i) T r ↔
        (N.job i).l ≤ T-1 ∧ T-1 < (N.job i).r := by
      unfold Net.visible
      omega
    simp [e]
  · rw [if_neg v]
    apply Finset.sum_eq_zero
    intro i _
    have h := a.order.bounds i
    have g := a.cols i
    have e : ¬Net.visible (N.job i) T r := by
      unfold Net.visible
      omega
    simp [e]

structure Panel (s : Spec) (k δ T : ℕ) (N : Net) (R F : N.Pick) : Prop where
  pos : 0 < T
  order : N.Ordered s 2 T
  begin_col : ∀ i, (N.job i).i = 2
  spans : ∀ i, (N.job i).r - (N.job i).l ≤ s.time (N.job i).d
  strict : ∀ i, R i ≠ true → (N.job i).r - (N.job i).l = s.time (N.job i).d
  full : ∀ t < T, N.level R t = k*s.L
  fits : ∀ t < T, N.level F t ≤ k*s.L
  low : ∀ p, N.level p (T-1) = k*s.L → k*s.L < N.load p T 1 + s.L
  red : ∀ r < 2, N.load R T r + s.a ≤ k*s.L
  blue : ∀ r < 2, N.load F T r + s.L ≤ k*s.L
  cost : N.gain s R = N.gain s F + δ

theorem complement {s : Spec} {T E k δ : ℕ} {A : Pair} (c : Contrast s δ A T)
    (hk : A.work.count+2 ≤ k) (can : Can s E) (le : E ≤ s.L) :
    ∃ B : Net, Flat B s T 2 ∧ ∀ t < T,
      A.work.level A.red t + B.level (all B) t + E = k*s.L := by
  let d t := k*s.L - (A.work.level A.red t + E)
  have each (t : ℕ) :
      Can s (d t) ∧ A.work.level A.red t + d t + E = k*s.L := by
    let f i := if A.red i then (if (A.work.job i).l ≤ t ∧ t < (A.work.job i).r
      then (A.work.job i).d else 0) else 0
    have sz (i) : f i = 0 ∨ s.size (f i) := by
      unfold f
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr (c.ok.good.sizes i)
    obtain ⟨x,y,g⟩ := provision s f sz (cover can le) hk
    change A.work.level A.red t + _ + E = k*s.L at g
    unfold d
    exact ⟨⟨x,y,by omega⟩,by omega⟩
  obtain ⟨B,h,v⟩ := filler (by decide : 2 ≤ 2) d (T:=T) (fun t _ => (each t).1)
  exact ⟨B,h,fun t lt => by rw [v t lt]; exact (each t).2⟩

theorem Flat.card_bound {s : Spec} {T j : ℕ} {N : Net} (b : Flat N s T j) :
    N.count ≤ ∑ t ∈ Finset.range T, N.level (all N) t := by
  have first (i : N.Id) := b.order.bounds i
  unfold Net.level Net.eval
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i : N.Id, 1 := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]; rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have u := first i
      apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (lt_of_lt_of_le u.2.1 u.2.2)))
      simp only [all, ↓reduceIte,le_refl,true_and,u.2.1]
      exact s.pos (b.order.sizes i)

theorem make_panel_bounded {s : Spec} {T k δ : ℕ} {A : Pair} (c : Contrast s δ A T)
    (hk : A.work.count+2 ≤ k) :
    ∃ N : Net, ∃ R F : N.Pick, Panel s k δ T N R F ∧
      N.count ≤ A.work.count + T * (k*s.L) := by
  obtain ⟨E,e,u,r,z⟩ := quota s
  obtain ⟨B,h,w⟩ := complement c hk e z.le
  obtain ⟨D,g,v⟩ := filler (by decide : 0 ≤ 2) (fun _ => E) (T:=T) (fun _ _ => e)
  let M := A.work.plus B
  let N := M.plus D
  let plan : A.work.Pick → N.Pick := fun (p : A.work.Pick) =>
     (Sum.elim (Sum.elim p (all B)) (all D) : N.Pick)
  have m := (of_long c.ok).add h
  have time := c.time
  have last : T-1 < T := by omega
  have late (p : A.work.Pick) (l) (hl : l < 2) :
      N.load (plan p) T l = A.work.level p (T-1) + B.level (all B) (T-1) := by
    unfold N
    rw [Net.load_plus,m.exit _ time,g.exit _ time,if_pos hl,if_neg (Nat.not_lt_zero _),add_zero]
    exact Net.level_plus _ _
  have size : N.count ≤ A.work.count + T * (k*s.L) := by
    unfold N M
    rw [Net.count_plus,Net.count_plus,add_assoc]
    apply Nat.add_le_add_left
    refine (Nat.add_le_add h.card_bound g.card_bound).trans ?_
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _t ∈ Finset.range T, k*s.L := by
        apply Finset.sum_le_sum
        intro t ht
        have f := w t (Finset.mem_range.mp ht)
        rw [v t (Finset.mem_range.mp ht)]
        omega
      _ = _ := by simp
  refine ⟨N,plan A.red,plan A.blue,⟨time,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,size⟩
  · refine ⟨?_,?_,?_⟩
    · rintro (i|i)
      · exact m.order.bounds i
      · exact g.order.bounds i
    · rintro (i|i)
      · exact m.order.cols i
      · exact g.order.cols i
    · rintro (i|i)
      · exact m.order.sizes i
      · exact g.order.sizes i
  · rintro (i|i)
    · exact (m.cols i).1
    · exact (g.cols i).1
  · rintro (i|i)
    · exact m.span i
    · exact g.span i
  · rintro ((i|i)|i) a
    · exact c.ok.good.span i
    · exact (a rfl).elim
    · exact (a rfl).elim
  · intro t lt
    unfold N M
    rw [Net.level_plus,Net.level_plus]
    exact (congrArg (fun n => A.work.level A.red t + B.level (all B) t + n)
      (v t lt)).trans (w t lt)
  · intro t lt
    unfold N M
    rw [Net.level_plus,Net.level_plus]
    change A.work.level A.blue t + B.level (all B) t + D.level (all D) t ≤ _
    have := c.rows t lt
    specialize w t lt
    specialize v t lt
    omega
  · intro p a
    unfold N at a ⊢
    rw [Net.level_plus] at a
    rw [Net.load_plus,m.exit _ time,g.exit _ time,if_pos (show 1 < 2 by decide),
      if_neg (Nat.not_lt_zero _),add_zero]
    have b : D.level (p ∘ Sum.inr) (T-1) ≤ E := by
      rw [← v (T-1) last]
      apply Finset.sum_le_sum
      intro i _
      simp only [all,↓reduceIte]
      split <;> omega
    exact a.symm.trans_lt (Nat.add_lt_add_left (b.trans_lt z) _)
  · intro l hl
    rw [late _ l hl]
    specialize w (T-1) last
    omega
  · intro l hl
    rw [late _ l hl]
    specialize w (T-1) last
    have := c.space
    omega
  · have gain (p) : N.gain s (plan p) =
        A.work.gain s p + B.gain s (all B) + D.gain s (all D) := by
      unfold Net.gain N M
      rw [Net.eval_plus, Net.eval_plus]
      rfl
    rw [gain,gain,c.charge]
    omega

theorem make_panel {s : Spec} {T k δ : ℕ} {A : Pair} (c : Contrast s δ A T)
    (hk : A.work.count+2 ≤ k) :
    ∃ N : Net, ∃ R F : N.Pick, Panel s k δ T N R F := by
  obtain ⟨N,R,F,a,_⟩ := make_panel_bounded c hk
  exact ⟨N,R,F,a⟩

theorem available {s : Spec} {δ : ℕ} (ok : Spectrum s δ) (h : 0 < δ) :
    ∃ k₀ T, ∀ k ≥ k₀, ∃ N : Net, ∃ R F : N.Pick, Panel s k δ T N R F := by
  obtain ⟨A,T,c⟩ := realize ok h
  exact ⟨_,T,fun _ l => make_panel c l⟩

end Twin.Gap
