import Twin.SeamPut
import Twin.Sharp

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

def Low (L : Line I) (p : I → Bool) (C n d : ℕ) :=
  ∃ a, Physical L p C a ∧ ∀ i,n≤L.r i → d≤a i

structure Dock (s : Spec) (L : Line I) (C n : ℕ) (p q : I → Bool) : Prop where
  word : L.Word s
  bound : n ≤ Line.length I
  opens : ∀ i,L.l i<n
  red : Low L p C n (s.L+s.a)
  blue : Low L q C n (2*s.L)
  cost : L.value s q+Gap.least s=L.value s p
  best : ∀ x,L.LP C x → L.profit s x≤L.value s p
  late : ∀ r,L.Fits r C → L.value s p≤L.value s r →
    (C:ℝ) < back L n (L.units r) + ((2*s.L:ℕ):ℝ)

theorem fit {a p} (w : L.Word s) (d : Physical L p C a) : L.Fits p C :=
  (w.optional_iff _).mp (Capsule.Board.weaker d.valid)

theorem whole {p} (w : L.Word s) (u : L.Fits p C)
    (b : ∀ x,L.LP C x → L.profit s x≤L.value s p) :
    L.opt s (L.LP C) (L.value s p) (L.units p) := by
  refine ⟨⟨(L.binary p).mpr u,?_⟩,w.binary_profit _,b⟩
  intro g h a r e
  funext i
  obtain ⟨x,y⟩ := a.1 i
  obtain ⟨z,t⟩ := r.1 i
  specialize e i
  cases m : p i <;> simp only [Line.units,m,↓reduceIte,Bool.false_eq_true] at e ⊢ <;> linarith

theorem loss {X : ℕ} (w : L.Word s) (p q)
    (u : L.Fits p C) (v : L.Fits q C) (e : L.value s p=X)
    (b : ∀ x,L.LP C x → L.profit s x≤X) :
    L.value s q=X ∨ L.value s q+Gap.least s≤X := by
  subst X
  have d := b _ ((L.binary q).mpr v)
  rw [w.binary_profit,Nat.cast_le] at d
  exact d.eq_or_lt.imp_right (fun g => Gap.strict (w.path_spectrum u v b) g)

namespace Dock
variable {v : ℕ} {F : Formula v} {p q : I → Bool}
variable (h : Dock s L (capacity s v) n p q)
include h

theorem joint (F : Formula v) : Joint s L (body s F).path n (Seam.split s F) := by
  refine ⟨h.word,(body s F).valid,h.bound,?_,h.opens,later⟩
  unfold Seam.split Pier.Views.cut
  exact (card_filter_le _ _).trans (by simp [Line.length])
end Dock

end
end Twin.Seam

