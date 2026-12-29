import Twin.Normalize

namespace Twin.Gap
open Finset

abbrev Bars := List (ℕ × ℤ)
def area (bs : Bars) := (bs.map Prod.snd).sum
def level (p t : ℕ) (bs : Bars) :=
  (bs.map (fun b => if b.1 ≤ t ∧ t < b.1+p then b.2 else (0:ℤ))).sum

theorem short {T p : ℕ} (X : ℕ → ℤ) (h : T < p) {r : ℕ} (_hr : r < p) :
    slice p r T X = if r < T then X r else 0 := by
  have e : slice p r T X = ∑ i ∈ range T, if i = r then X i else 0 := by
    apply sum_congr rfl
    intro i u
    rw [Nat.mod_eq_of_lt ((mem_range.mp u).trans h)]
  simp only [e,sum_ite_eq',mem_range]

theorem smaller {p r l k : ℕ} (X : ℕ → ℤ) (hr : r < p) (e : l+p = k+1)
    {u : ℤ} (v : slice p r (k+1) X = u) (hp : 0 < p) :
    slice p r k (fun i => X i - if l ≤ i ∧ i < l+p then X k else 0) = u-X k := by
  let Y := fun i => if l ≤ i ∧ i < l+p then X k else 0
  have q : Y k = X k := if_pos (by omega)
  have z : slice p r (k+1) Y = X k := whole _ _ _ _ e.le hr _
  rw [← v]
  nth_rw 2 [← z]
  unfold slice
  rw [← sum_sub_distrib,sum_range_succ]
  have zero : (if k % p = r then X k else 0) - (if k % p = r then Y k else 0) = 0 := by
    rw [q,sub_self]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro i _
  by_cases h : i%p = r <;> simp [h,Y]

theorem decompose {p T : ℕ} (hp : 0 < p) (X : ℕ → ℤ) {u : ℤ}
    (ok : ∀ r < p, slice p r T X = u) :
    ∃ bs : Bars, (∀ b ∈ bs, b.1+p ≤ T) ∧ area bs = u ∧
        ∀ t, level p t bs = if t < T then X t else 0 := by
  induction T generalizing X u with
  | zero =>
    have h := ok 0 hp
    simp [slice] at h
    exact ⟨[],by simp,by simp [area,h],by simp [level]⟩
  | succ k ih =>
    by_cases z : k+1 < p
    · have e := ok (k+1) z
      rw [short X z z,if_neg (by omega)] at e
      refine ⟨[],by simp,by simp [area,e],?_⟩
      intro t
      simp only [level,List.map_nil,List.sum_nil]
      split
      · next h =>
        have f := ok t (by omega)
        rw [short X z (by omega),if_pos h] at f
        omega
      · rfl
    let l := k+1-p
    have h : l+p = k+1 := Nat.sub_add_cancel (le_of_not_gt z)
    let Y := fun i => X i - if l ≤ i ∧ i < l+p then X k else 0
    obtain ⟨bs,g,b,f⟩ := ih Y (u:=u-X k) (fun r hr => smaller X hr h (ok _ hr) hp)
    refine ⟨(l,X k)::bs,?_,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact h.le
      exact (g _ m).trans (Nat.le_succ k)
    · change X k + area bs = _
      omega
    · intro t
      change (if l ≤ t ∧ t < l+p then X k else 0) + level p t bs = _
      rw [f]
      by_cases e : t = k
      · subst t
        simp [show l ≤ k by omega,h]
      simp only [Y]
      split_ifs <;> omega

end Twin.Gap
