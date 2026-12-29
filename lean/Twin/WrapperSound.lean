import Twin.Wrapper
namespace Twin.Wrap
open Row Series

variable {n k : ℕ} {S : Finset (Col n k)}

theorem partner (hk : 2 ≤ k) (card : S.card = k) (i : Col n k) (hi : i ∈ S) :
    ∃ j ∈ S, i ≠ j := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_cases e : i = a
  · subst i
    exact ⟨b,hb,ne⟩
  exact ⟨a,ha,e⟩

theorem forced_entry (hk : 2 ≤ k) (card : S.card = k) (free : (initGraph n k).Free S) :
    S = entry n k := by
  apply Finset.eq_of_subset_of_card_le _ ((entry_card _ (by omega)).trans card.symm).le
  intro i hi
  obtain ⟨j,hj,ne⟩ := partner hk card i hi
  by_contra a
  rcases lt_or_gt_of_ne ne with l|l
  · exact free i j l (by simp [initGraph,a]) hi hj
  exact free j i l (by simp [initGraph,a]) hj hi

theorem no_low (s : Spec) (hk : 0 < k) (h : below (mark s (entry n k)) (mark s S)) :
    lower n k ∉ S := by
  intro e
  have a := h 1
  have z : pre (mark s (entry n k)) 1 = 0 := by
    rw [mark_count]
    apply Finset.sum_eq_zero
    intro i hi
    have := ((entry_mem hk _).mp hi).1
    exact if_neg (by omega)
  rw [z,mark_count] at a
  have b := Finset.single_le_sum (f:=fun i : Col n k => if i.val < 1 then s.L else 0)
    (fun _ _ => Nat.zero_le _) e
  have pos := s.L_pos
  simp only [lower,Nat.zero_lt_one,if_true] at b
  exact (not_le.mpr pos) (b.trans a)

theorem real_side (G : Graph n) (hk : 2 ≤ k) (card : S.card = k)
    (free : (body G k).Free S) (absent : lower n k ∉ S) :
    ∀ i ∈ S, i ∈ Set.range (shift n k) := by
  have law (i j : Col n k) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
      (i ∈ spare n k ∧ j ∈ spare n k) ∨
        (i ∈ Set.range (shift n k) ∧ j ∈ Set.range (shift n k)) := by
    have e : body G k i j = false :=
      Bool.eq_false_iff.mpr (fun a => free i j lt a hi hj)
    simp only [body,Bool.not_eq_false',decide_eq_true_eq] at e
    rcases e with e|⟨a,b,ha,hb,_⟩
    · exact Or.inl e
    exact Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  intro i hi
  by_contra h
  have with_i (j : Col n k) (hj : j ∈ S) (ne : i ≠ j) :
      i ∈ spare n k ∧ j ∈ spare n k := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact (law i j hi hj l).resolve_right (fun a => h a.1)
    exact ((law j i hj hi l).resolve_right (fun a => h a.2)).symm
  obtain ⟨p,hp,ne⟩ := partner hk card i hi
  have sub : S ⊆ spare n k := by
    intro j hj
    by_cases e : i = j
    · subst j
      exact (with_i p hp ne).1
    exact (with_i j hj e).2
  have eq := Finset.eq_of_subset_of_card_le sub ((spare_card n (by omega)).trans card.symm).le
  apply absent
  rw [eq]
  exact Finset.mem_insert_self _ _

variable {s : Spec} {F : ℕ → Graph n} {r : ℕ}

theorem from_body (hk : 2 ≤ k) (a : Has s (stages F k) k (r+2)) : Has s F k r := by
  obtain ⟨P,b⟩ := a
  have atBody (t : ℕ) (ht : t < r) : (P (t+2)).card = k ∧ (body (F t) k).Free (P (t+2)) :=
    b.localSet _ (Nat.zero_le _) (by omega)
  have left (t : ℕ) (h : t < r+2) : below (mark s (P 0)) (mark s (P t)) := by
    induction t with
    | zero => exact below.refl _
    | succ t ih => exact (ih (by omega)).trans (b.move _ (Nat.zero_le _) (by omega))
  have init := b.localSet 0 le_rfl (by omega)
  have first := forced_entry hk init.1 init.2
  let X := fun i => backSet (shift n k) (P (i+2))
  have eq (i : ℕ) (h : i < r) : (X i).map (shift n k).toEmbedding = P (i+2) := by
    have g := left (i+2) (by omega)
    rw [first] at g
    exact backSet_map _ (real_side _ hk (atBody i h).1 (atBody i h).2 (no_low s (by omega) g))
  refine ⟨X,⟨?_,?_⟩⟩
  · intro t _ ht
    rw [← Finset.card_map (shift n k).toEmbedding,← real_free (F t) (k:=k) (by omega),eq _ (by omega)]
    exact atBody t (by omega)
  · intro t _ ht
    rw [← below_map (shift n k),eq _ (by omega),eq _ (by omega)]
    exact b.move (t+2) (Nat.zero_le _) (by omega)

end Twin.Wrap
