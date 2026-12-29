import Twin.Series

/-!
Unused columns may be deleted before constructing the intervals.
Every ordinal prefix is preserved by the induced rank map.
-/
namespace Twin.Series
open Row
variable {n m : ℕ} (e : Fin m ↪o Fin n) (F : ℕ → Graph n)

def restrictGraph (t : ℕ) : Graph m := fun i j => F t (e i) (e j)

def backSet (U : Finset (Fin n)) := Finset.univ.filter (fun i => e i ∈ U)

theorem backSet_map {U : Finset (Fin n)} (h : ∀ i ∈ U, i ∈ Set.range e) :
    (backSet e U).map e.toEmbedding = U := by
  ext i
  constructor
  · intro p
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp p
    exact (Finset.mem_filter.mp hx).2
  · intro p
    obtain ⟨x,rfl⟩ := h i p
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩

theorem free_map (t : ℕ) (S : Finset (Fin m)) :
    (F t).Free (S.map e.toEmbedding) ↔ (restrictGraph e F t).Free S := by
  constructor
  · intro f i j lt g hi hj
    exact f _ _ (e.strictMono lt) g (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro f p q lt g hp hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
    exact f i j (e.lt_iff_lt.mp lt) g hi hj

theorem mark_count (s : Spec) (S : Finset (Fin n)) (r : ℕ) :
    pre (mark s S) r = ∑ i ∈ S, if i.val < r then s.L else 0 := by
  rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
  unfold pre mark
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.univ_inter]
  split_ifs <;> rfl

theorem equal_sum (s : Spec) (S : Finset (Fin m)) (r u : ℕ)
    (q : ∀ i, (e i).val < r ↔ i.val < u) :
    pre (mark s (S.map e.toEmbedding)) r = pre (mark s S) u := by
  rw [mark_count,mark_count,Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => if_congr (q i) rfl rfl

theorem subcut (r : ℕ) : ∃ u, ∀ i, (e i).val < r ↔ i.val < u := by
  let P := Finset.univ.filter fun i => r ≤ (e i).val
  by_cases b : P.Nonempty
  · obtain ⟨a,h,low⟩ := Finset.exists_min_image P Fin.val b
    have ha := (Finset.mem_filter.mp h).2
    refine ⟨a.val,?_⟩
    intro i
    constructor
    · intro g
      exact e.lt_iff_lt.mp (show e i < e a from g.trans_le ha)
    · intro g
      exact lt_of_not_ge fun p => not_le.mpr g (low i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,p⟩))
  refine ⟨m,fun i => ⟨fun _ => i.isLt,fun _ => lt_of_not_ge fun p => b ?_⟩⟩
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩

theorem supercut (u : ℕ) : ∃ r, ∀ i, (e i).val < r ↔ i.val < u := by
  by_cases h : u < m
  · exact ⟨(e ⟨u,h⟩).val,fun i => e.lt_iff_lt⟩
  exact ⟨n,fun i => ⟨fun _ => by omega,fun _ => (e i).isLt⟩⟩

theorem below_map (s : Spec) (S U : Finset (Fin m)) :
    below (mark s (S.map e.toEmbedding)) (mark s (U.map e.toEmbedding)) ↔
    below (mark s S) (mark s U) := by
  constructor
  · intro h u
    obtain ⟨r,p⟩ := supercut e u
    rw [← equal_sum e s _ r u p,← equal_sum e s _ r u p]
    exact h r
  · intro h r
    obtain ⟨u,p⟩ := subcut e r
    rw [equal_sum e s _ r u p,equal_sum e s _ r u p]
    exact h u

theorem restrict_iff (s : Spec) (k r : ℕ)
    (covered : ∀ t, t < r → ∀ S : Finset (Fin n), S.card = k → (F t).Free S →
      ∀ i ∈ S, i ∈ Set.range e) :
    Has s F k r ↔ Has s (restrictGraph e F) k r := by
  constructor
  · rintro ⟨S,a⟩
    have eq (t : ℕ) (h : t < r) : (backSet e (S t)).map e.toEmbedding = S t := by
      obtain ⟨c,f⟩ := a.localSet t (Nat.zero_le _) (by omega)
      exact backSet_map e (covered t h _ c f)
    refine ⟨fun t => backSet e (S t),⟨?_,?_⟩⟩
    · intro t h g
      obtain ⟨c,f⟩ := a.localSet t h g
      rw [← Finset.card_map e.toEmbedding,← free_map,eq t (by omega)]
      exact ⟨c,f⟩
    · intro t h g
      rw [← below_map e,eq _ (by omega),eq _ (by omega)]
      exact a.move t h g
  · rintro ⟨S,a⟩
    refine ⟨fun t => (S t).map e.toEmbedding,⟨?_,?_⟩⟩
    · intro t h g
      rw [Finset.card_map,free_map]
      exact a.localSet t h g
    · intro t h g
      rw [below_map]
      exact a.move t h g

end Twin.Series
