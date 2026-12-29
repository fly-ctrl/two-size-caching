import Twin.SeamTotals

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}
variable {A : Gap.Pair}
abbrev smallJobs (s : Spec) (A : Gap.Pair) (T U : ℕ) := tickets A.work A.red T s.a s.m U
abbrev bigJobs (s : Spec) (A : Gap.Pair) (T V : ℕ) := tickets A.work A.red T s.b s.h V

theorem boardRed {δ} (a : Gap.Contrast s δ A T) (w : Widths s A.work.count U V W)
    (b : Tier s i j) (t : Fin T) :
    ∃ u v,Fitted A.work s A.red t.val (volume s W A.work.count)
      (if t.val+1=T then s.L+s.a else 0) i j (smallJobs s A T U t) (bigJobs s A T V t)
        (home A.work s W) u v := by
  have g : (if t.val+1=T then s.L+s.a else 0) ≤ s.L+s.a := by split <;> omega
  obtain ⟨x,y,e⟩ := plain w.align w.fill.le (g.trans b.first)
    (g.trans (b.enough.trans w.low.1)) j
  exact e.extend a.ok w.align (g.trans (b.enough.trans w.low.2)) rfl rfl

theorem boardBlue {δ} (a : Gap.Contrast s δ A T) (w : Widths s A.work.count U V W)
    (b : Tier s i j) (t : Fin T) :
    ∃ u v,Fitted A.work s A.blue t.val (volume s W A.work.count)
      (if t.val+1=T then 2*s.L else 0) i j (smallJobs s A T U t) (bigJobs s A T V t)
        (home A.work s W) u v := by
  obtain ⟨u,c,x⟩ := tickets_blue A.work A.red A.blue t s.a s.m_pos w.left
  obtain ⟨v,d,y⟩ := tickets_blue A.work A.red A.blue t s.b s.h_pos w.right
  have f : s.a*u+s.b*v+A.work.level A.red t.val=W+A.work.level A.blue t.val := by
    have h := ledger a.ok A.red w t
    rw [x,y,mul_add,mul_add] at h
    unfold volume at h
    have := vacant_space a.ok A.blue t.val
    omega
  split
  · rename_i l
    have r := a.space
    rw [show T-1=t.val by omega] at r
    obtain ⟨m,n,h⟩ := tier_pool b w.align w.low.2 c d (by omega)
    exact h.extend a.ok w.align w.low.2 x y
  have := a.rows _ t.isLt
  obtain ⟨m,n,h⟩ := plain w.align (U:=u) (V:=v) (by omega)
    (i:=i) (l:=0) (Nat.zero_le _) (Nat.zero_le _) j
  exact h.extend a.ok w.align (Nat.zero_le _) x y

theorem full_service (h : Gap.Pair.Straight N s T) (z : d≤W) (g : s.L∣W)
    (e : ∀ t,∃ u v,Fitted N s p t.val (volume s W N.count)
      (if t.val+1=T then d else 0) i j (x t) (y t) (home N s W) u v) :
    Low ((deck (scheme N s i j x y) s T).splitLine 3)
      (keep s T (selectAll p s i j x y)) (volume s W N.count+s.L)
      (row (deck (scheme N s i j x y) s T) T) d := by
  choose u v eq using e
  exact (unionLayout (home_layout h p g z) eq).low (scheme_regular h p)
    (dvd_add (dvd_add g (dvd_mul_left ..)) (dvd_mul_left ..)) (by unfold volume;omega)

end
end Twin.Seam
