import Twin.RaysCarry

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Switch

variable {s : Spec} {n : ℕ} {V W : Row n} {M : Finset (Fin n)}
    {a b : Fin n} (z : Switch s M V W a b)

include z

theorem prev {k : ℕ} (h : k≤n) :
    pre V k + (if k=1 then s.L else 0) = pre W k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have q := ih (by omega)
    let i : Fin n := ⟨k,h⟩
    change pre V (i.val+1)+_=pre W (i.val+1)
    rw [pre_step,pre_step]
    have r : i.val=k := rfl
    have := z.left
    have := z.right
    by_cases l : i=a
    · rw [l,z.va,z.wa,z.left]
      rw [show k=0 by omega] at q ⊢
      simp [two_mul]
    by_cases g : i=b
    · rw [g,z.vb,z.wb,z.right]
      rw [show k=1 by omega] at q ⊢
      simp only [↓reduceIte,show (1:ℕ)+1≠1 by decide] at q ⊢
      omega
    rw [z.fixed i l g,r]
    rw [if_neg (show k≠1 by omega)] at q
    rw [if_neg (show k+1≠1 by omega)]
    omega

theorem clear {i j : Fin n} {x y f g : ℕ} (u : window V i x f) (w : window W j y g) :
    Apart x f y g ∨ i=j ∨ i=b ∧ j=a := by
  have := z.left
  have := z.right
  rcases lt_trichotomy i j with h|h|h
  · have e := z.prev j.isLt.le
    exact .inl (.inl (u.2.trans ((increasing V h).trans
      (((Nat.le_add_right _ _).trans_eq e).trans w.1))))
  · exact .inr (.inl h)
  by_cases g : i=b ∧ j=a
  · exact .inr (.inr g)
  have e := z.prev i.isLt.le
  rw [if_neg (show i.val≠1 by omega),add_zero] at e
  exact .inl (.inr (w.2.trans ((increasing W h).trans (e.symm.le.trans u.1))))

end Switch

end

end Twin.Rays
