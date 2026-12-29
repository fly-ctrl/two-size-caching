import Twin.AmountOnly

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

def seq (L : Line I) (M : Line J) := merge L M (Line.length I) 0

theorem passes (a : L.Word s) (b : M.Word s) : Joint s L M (Line.length I) 0 :=
  ⟨a,b,le_rfl,Nat.zero_le _,fun i => a.bound (i,false),fun _ => Nat.zero_le _⟩

theorem seq_word (a : L.Word s) (b : M.Word s) : (seq L M).Word s := (passes a b).word

theorem seq_value (s : Spec) (p : I → Bool) (q : J → Bool) :
    (seq L M).value s (Sum.elim p q) = L.value s p + M.value s q :=
  value_add L M s _ _ _

theorem seq_fit (a : L.Word s) (b : M.Word s) {g}
    (h : (seq L M).Fits g C) : L.Fits (g ∘ Sum.inl) C ∧ M.Fits (g ∘ Sum.inr) C := by
  have t := (passes a b).pull (((seq L M).binary g).mpr h)
  exact ⟨(L.binary _).mp t.1,(M.binary _).mp t.2⟩

def holds (L : Line I) (s : Spec) (C z : ℕ) :=
  ∃ p a,Physical L p C a ∧ L.value s p=z

theorem seq_place (a : L.Word s) (b : M.Word s) (c : holds L s C X) (d : holds M s C Y) :
    holds (seq L M) s C (X+Y) := by
  obtain ⟨l,f,u,rfl⟩ := c
  obtain ⟨r,g,v,rfl⟩ := d
  exact ⟨_,_,(passes a b).physical u v 0 (fun _ _ => Nat.zero_le _)
    (fun _ e => (Nat.not_lt_zero _ e).elim),seq_value ..⟩

theorem bypass (a : L.Word s) (b : s.b≤C) : holds L s C 0 := by
  refine ⟨fun _ => false,fun _ => 0,⟨?_,?_⟩,by simp [Line.value]⟩
  · intro i
    exact ⟨dvd_zero _,by simpa only [zero_add] using (s.small (a.sizes i)).trans b⟩
  intro e i j ne u v
  exact (ne ((u.resolve_right (fun x => Bool.false_ne_true x.2)).trans
    (v.resolve_right (fun x => Bool.false_ne_true x.2)).symm)).elim

structure Cert (L : Line I) (s : Spec) (C Z : ℕ) (x : I → ℝ) : Prop where
  word : L.Word s
  upper : L.opt s (L.LP C) Z x
  valid : L.forcedLP C x

theorem Cert.combine (a : Cert L s C X x) (b : Cert M s C Y y) :
    Cert (seq L M) s C (X+Y) (Sum.elim x y) := by
  have l : LastLP L C (Line.length I) 0 x := by
    refine ⟨a.valid,?_,fun e h => ((a.word.bound e).not_ge h).elim⟩
    have q : ∀ i,L.r i < Line.length I := fun i => a.word.bound (i,true)
    simp [back,not_le.mpr (q _)]
  have r : FirstLP M C 0 0 y :=
    ⟨b.valid,by simp [front],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have t := (passes a.word b.word).joined l r a.upper b.upper
  exact ⟨seq_word a.word b.word,t.1,t.2.1.1⟩

end
end Twin.Amount

