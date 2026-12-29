import Twin.Spliced

/-! A known feasible score and a matching lower bound on all non-affirmative bills. -/
namespace Twin
open Line Gap

structure Wire.TwoBills (w : Wire) (s : Spec) (f : Bool) (C B : ℕ) (P : Prop) : Prop where
  twice : w.Twice s
  incumbent : w.Bill s f C (B+least s)
  yes : P → w.Minimum s f C B
  no : ¬P → w.Minimum s f C (B+least s)

theorem Wire.TwoBills.iff {w : Wire} {s : Spec} {f : Bool} {C B : ℕ} {P : Prop}
    (a : w.TwoBills s f C B P) : P ↔ w.CacheYes s f C B := by
  refine ⟨fun p => (a.yes p).1.yes, fun b => Classical.byContradiction fun g => ?_⟩
  have := (a.no g).2 B b
  have := (Gap.minimum s).1
  omega

namespace Line

variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {P : Prop} {C Z : ℕ}

structure Window (L : Line I) (s : Spec) (D : (I → Bool) → Prop) (Z : ℕ) (P : Prop) : Prop where
  allowance : 2 * least s ≤ Z
  incumbent : ∃ p, D p ∧ L.value s p + least s = Z
  yes : P → ∃ p, D p ∧ L.value s p = Z
  high : ∀ p, D p → L.value s p ≤ Z
  no : ¬P → ∀ p, D p → L.value s p + least s ≤ Z

namespace Window

theorem bills {f : Bool} (a : L.Word s) (c : Number I)
    (q : L.Window s (fun p => L.Possible f p C) Z P) :
    (Wire.encode a.input c).TwoBills s f C (L.budget s Z) P := by
  obtain ⟨p,h,e⟩ := q.incumbent
  have t := a.exact_bill c p h e q.allowance
  refine ⟨Wire.twice a.input_twice c,t,?_,fun g => ⟨t,?_⟩⟩
  · intro j
    obtain ⟨u,v,b⟩ := q.yes j
    have w := a.exact_bill (d:=0) c u v b (Nat.zero_le _)
    exact ⟨w,a.floor c q.high⟩
  · intro z j
    obtain ⟨x,b,l⟩ := (Wire.iff_cache _ _ _ _ _ _).mpr j
    have u := q.no g _ (a.project b)
    have v := a.bill b
    have lim : L.value s p ≤ L.allFees s := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    have := q.allowance
    unfold budget
    omega

variable (q : L.Window s (fun p => L.Fits p C) Z P)
include q

theorem path : P ↔ L.PathYes s C Z := by
  constructor
  · intro j
    obtain ⟨p,h,e⟩ := q.yes j
    exact ⟨p,h,e.ge⟩
  · rintro ⟨p,h,e⟩
    by_contra g
    have := q.no g p h
    have := (Gap.minimum s).1
    omega

theorem two (a : L.Word s) (c : Number I) :
    (Wire.encode a.input c).TwoBills s false C (L.budget s Z) P := by
  apply bills
  simpa only [a.optional_iff] using
    (show L.Window s (fun p => L.Fits p C) Z P from q)

theorem padded (a : L.Word s) (c : Number I) :
    ((Wire.encode a.input c).expand s).TwoBills s true (C+s.b)
      ((L.pad s).budget s (Z+guardValue I s)) P := by
  rw [Wire.expand_eq _ a]
  apply bills
  have h (p : I → Bool) (b : L.Fits p C) (d : ℕ) (e : L.value s p + d = Z) :
      ∃ y, (L.pad s).Possible true y (C+s.b) ∧
        (L.pad s).value s y + d = Z + guardValue I s := by
    let y : More I → Bool := Sum.elim p (fun _ => true)
    refine ⟨y,(a.forced_iff y).mpr b,?_⟩
    rw [pad_value]
    have yq : y ∘ Sum.inl = p := rfl
    have yt (t) : y (.inr t) = true := rfl
    simp only [yt, ↓reduceIte, yq,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,guardValue]
    rw [add_right_comm,e]
  have g (p : More I → Bool) :
      (L.pad s).value s p ≤ L.value s (p ∘ Sum.inl) + guardValue I s := by
    rw [pad_value]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _t : Fin (length I), s.cb := by
        apply Finset.sum_le_sum
        intro j _
        split <;> omega
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,smul_eq_mul,guardValue]
  refine ⟨q.allowance.trans (Nat.le_add_right _ _),?_,?_,?_,?_⟩
  · obtain ⟨p,u,v⟩ := q.incumbent
    exact h p u _ v
  · intro j
    obtain ⟨p,u,v⟩ := q.yes j
    exact h p u 0 v
  · intro p u
    exact (g p).trans (Nat.add_le_add_right (q.high _ ((a.forced_iff p).mp u)) _)
  · intro j p u
    have := q.no j _ ((a.forced_iff p).mp u)
    have := g p
    omega

end Window
end Line
end Twin
