import Twin.Bills

namespace Twin
open Line

def Wire.Minimum (w : Wire) (s : Spec) (f : Bool) (C B : ℕ) :=
  w.Bill s f C B ∧ ∀ b, w.CacheYes s f C b → B ≤ b

theorem Wire.Bill.yes {w : Wire} {s : Spec} {f : Bool} {C B : ℕ} (a : w.Bill s f C B) :
    w.CacheYes s f C B := by
  obtain ⟨b,x,h,g⟩ := a
  exact ⟨b,x,h,g.le⟩

theorem Wire.minimum {w : Wire} {s : Spec} {f : Bool} {C B : ℕ}
    (a : w.CacheYes s f C B) (low : ∀ b, w.CacheYes s f C b → B ≤ b) :
    w.Minimum s f C B := by
  obtain ⟨b,x,h,g⟩ := a
  exact ⟨⟨b,x,h,le_antisymm g (low _ ⟨b,x,h,le_rfl⟩)⟩,low⟩

theorem Wire.one_step {w : Wire} {s : Spec} {f : Bool} {C B : ℕ} {P : Prop}
    (a : P ↔ w.CacheYes s f C B) (b : w.Bill s f C (B+1))
    (low : ∀ z, w.CacheYes s f C z → B ≤ z) :
    (P → w.Minimum s f C B) ∧ (¬P → w.Minimum s f C (B+1)) := by
  refine ⟨fun h => minimum (a.mp h) low,fun h => ⟨b,?_⟩⟩
  intro z q
  have := low z q
  exact Nat.lt_of_le_of_ne this (fun e => h (a.mpr (e.symm ▸ q)))

theorem Line.Word.floor {I : Type} [Fintype I] {L : Line I} {s : Spec} (a : L.Word s)
    {f : Bool} {C Z : ℕ} (c : Number I)
    (h : ∀ p, L.Possible f p C → L.value s p ≤ Z) :
    ∀ b, (Wire.encode a.input c).CacheYes s f C b → L.budget s Z ≤ b := by
  intro b e
  obtain ⟨x,u,le⟩ := (Wire.iff_cache _ _ _ _ _ _).mpr e
  have := h _ (a.project u)
  have g := a.bill u
  unfold budget
  omega

namespace Series

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)

theorem bound {p} (h : (route s F k r).Fits p (k*s.L)) :
    (route s F k r).value s p ≤ score s F k r := by
  apply Nat.le_of_mul_le_mul_left _ s.scale_pos
  rw [area]
  have a := valid s F k r
  exact a.bound p ((a.split_fit _).mpr h)

theorem lower_cost :
    let W := output s F k r
    (∀ b, W.CacheYes s false (k*s.L) b → cheap s F k r ≤ b) ∧
    (∀ b, (W.expand s).CacheYes s true (k*s.L+s.b) b → full s F k r ≤ b) := by
  have a := indices s F k r
  have w : output s F k r = Wire.encode a.input (network s F k r).num := (valid s F k r).emit_eq
  dsimp only
  rw [w,Wire.expand_eq _ a]
  constructor
  · exact a.floor _ fun p h => bound s F k r ((a.optional_iff p).mp h)
  · apply a.expanded.floor
    intro p e
    have h := bound s F k r ((a.forced_iff p).mp e)
    rw [pad_value]
    apply Nat.add_le_add h
    unfold guardValue
    calc
      _ ≤ ∑ _t : Fin (length (network s F k r).Id), s.cb := by
        apply Finset.sum_le_sum
        intro j _
        split <;> omega
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,smul_eq_mul]

end Series
end Twin
