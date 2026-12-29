import Twin.Clock

/-!
On the dual clock, extend optimum-only jobs and shorten comparison-only
jobs to exactly their nominal spans. The signed profile stays nonnegative.
-/
namespace Twin

namespace Gap
variable {I : Type} [Fintype I]

def diff (R F : I → Bool) (i : I) : ℤ := (if R i then 1 else 0) - (if F i then 1 else 0)

def profile (s : Spec) (d start : I → ℕ) (w : I → ℤ) (t : ℕ) :=
  ∑ i, if start i ≤ t ∧ t < start i + s.time (d i) then (d i:ℤ)*w i else 0

def conflict (s : Spec) (d : I → ℕ) (w : I → ℤ) :=
  ∃ start, ∀ t, 0 ≤ profile s d start w t

end Gap

namespace Board
noncomputable section
open Gap
variable {I : Type} [Fintype I] {T : ℕ}
variable (B : Board I T) (s : Spec) (P F : I → Bool)

theorem record (t : ℕ) :
    ((∑ i, if B.onRow t i then (B.d i:ℤ)*diff P F i else 0 : ℤ):ℝ) =
      B.total (B.allOf P) t - B.total (B.allOf F) t := by
  rw [total,total,Int.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases u : B.onRow t i <;> cases e : P i <;> cases f : F i <;>
    simp [allOf,diff,u,e,f]

theorem boundary {P : I → Bool} {f : Fin (T+1) → ℕ} (a : B.Clock s P f) (t : ℕ)
    (u v : Fin (T+1)) (p : f u ≤ t) (q : t < f v) :
    ∃ m, B.tight P m ∧ ∀ i : Fin (T+1), i.val ≤ m ↔ f i ≤ t := by
  let A := Finset.univ.filter (fun i => f i ≤ t)
  let D := Finset.univ.filter (fun i => t < f i)
  have h : A.Nonempty := ⟨u,by simp [A,p]⟩
  have k : D.Nonempty := ⟨v,by simp [D,q]⟩
  have g := (Finset.mem_filter.mp (A.max'_mem h)).2
  have l := (Finset.mem_filter.mp (D.min'_mem k)).2
  obtain ⟨m,x,y,z⟩ := a.2.1 _ _ (a.1.reflect_lt (lt_of_le_of_lt g l)) (lt_of_le_of_lt g l)
  refine ⟨m,z,fun i => ⟨?_,?_⟩⟩
  · intro b
    by_contra! e
    have r : (D.min' k).val ≤ i.val := D.min'_le i (by simp [D,e])
    omega
  · intro b
    have r : i.val ≤ (A.max' h).val := A.le_max' i (by simp [A,b])
    omega

theorem stretch {f : Fin (T+1) → ℕ} (a : B.Clock s P f)
    (rel : ∀ t, B.tight P t → B.total (B.allOf F) t ≤ B.total (B.allOf P) t) :
    ∀ t, 0 ≤ profile s B.d (f ∘ B.l) (diff P F) t := by
  intro t
  have small (i : I) :
      (if f (B.l i) ≤ t ∧ t < f (B.r i) then (B.d i:ℤ)*diff P F i else 0) ≤
      (if f (B.l i) ≤ t ∧ t < f (B.l i) + s.time (B.d i) then (B.d i:ℤ)*diff P F i else 0) := by
    have e := a.2.2 i
    cases x : P i <;> cases y : F i <;> simp [diff,x,y] at e ⊢ <;>
      split_ifs <;> omega
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => small i))
  by_cases h : ∃ i, f (B.l i) ≤ t ∧ t < f (B.r i)
  · obtain ⟨i,h,k⟩ := h
    obtain ⟨m,mf,p⟩ := B.boundary s a t _ _ h k
    have e (j) : (f (B.l j) ≤ t ∧ t < f (B.r j)) ↔ B.onRow m j := by
      unfold onRow
      rw [← not_le,← p,← p,not_le]
    simp only [e]
    have v := sub_nonneg.mpr (rel m mf)
    rw [← record] at v
    exact_mod_cast v
  · apply Finset.sum_nonneg
    intro i _
    rw [if_neg (fun p => h ⟨i,p⟩)]

theorem conflict_of_best (sz : ∀ i, s.size (B.d i)) (a : B.best s P)
    (h : B.okay (B.allOf F)) : Gap.conflict s B.d (diff P F) := by
  obtain ⟨f,p⟩ := B.clock s P sz a
  exact ⟨_,B.stretch s P F p (fun t u => (h.2 t).trans_eq u.symm)⟩
end
end Board
end Twin
