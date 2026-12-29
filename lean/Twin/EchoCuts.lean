import Twin.Echo

namespace Twin.Echo
open Line
variable {I : Type} {d R t u : ℕ} {L : Line I} {s : Spec}

theorem original (s : Spec) (L : Line I) (i : I) (h : u < step d R) :
    (line d R L s).active (start d R t + u) (.inl i) ↔ L.active t i := by
  change start d R (L.l i) ≤ start d R t + u ∧ start d R t + u < start d R (L.r i)
    ↔ L.l i ≤ t ∧ t < L.r i
  constructor
  · rintro ⟨x,y⟩
    exact ⟨le_of_not_gt fun l => by have := after d R l; omega,
      (inc d R).lt_iff_lt.mp (by omega)⟩
  · rintro ⟨x,y⟩
    have := (inc d R).monotone x
    have := after d R y
    omega

theorem localize {e : I × Bool} {j : Fin R} {i : Fin d} (h : u < step d R)
    (y : (line d R L s).active (start d R t + u) (.inr (e,j,i))) :
    L.atTime e = t ∧ offset d R j i false ≤ u ∧ u < offset d R j i true := by
  change start d R (L.atTime e)+offset d R j i false ≤ start d R t + u ∧
    start d R t + u < start d R (L.atTime e)+offset d R j i true at y
  rcases lt_trichotomy (L.atTime e) t with l|l|l
  · have := after d R l
    have := (inside j i true).2
    omega
  · rw [l] at y; omega
  have := after d R l
  omega

theorem old_only (s : Spec) (L : Line I) (d R t : ℕ)
    (x : (I × Bool) × Fin R × Fin d) :
    ¬(line d R L s).active (start d R t) (.inr x) := by
  rintro h
  obtain ⟨e,j,i⟩ := x
  have q := localize (t:=t) (s:=s) (L:=L) (step_pos d R) (e:=e) (j:=j) (i:=i) h
  exact not_le.mpr (inside j i false).1 q.2.1

variable [Fintype I] (a : L.Word s)
include a

theorem only_block (e : I × Bool) (j : Fin R) (i : Fin d) (v : Bool)
    (x : (I × Bool) × Fin R × Fin d)
    (h : (line d R L s).active ((line d R L s).atTime (.inr (e,j,i),v)) (.inr x)) :
    x.1 = e ∧ x.2.1 = j := by
  obtain ⟨f,k,y⟩ := x
  obtain ⟨q,g,w⟩ := localize (t:=L.atTime e) (L:=L) (s:=s)
    (inside j i v).2 (e:=f) (j:=k) (i:=y) h
  exact ⟨a.unique q, le_antisymm
    (le_of_not_gt fun l => (earlier l i y v false).not_ge g)
    (le_of_not_gt fun l => (earlier l y i true v).not_ge w.le)⟩

theorem middle (d R : ℕ) (e : I × Bool) (j : Fin R) (hd : 0 < d)
    (x : (I × Bool) × Fin R × Fin d) :
    (line d R L s).active (start d R (L.atTime e)+(j.val*(d+d)+d)) (.inr x) ↔
      x.1 = e ∧ x.2.1 = j := by
  constructor
  · intro h
    let y : Fin d := ⟨d-1,by omega⟩
    have eq : j.val*(d+d)+d = offset d R j y false := by
      simp only [offset,Bool.false_eq_true,↓reduceIte,y]
      omega
    rw [eq] at h
    exact only_block a e j y false x h
  · obtain ⟨f,k,y⟩ := x
    rintro ⟨eq,g⟩
    change f = e at eq
    change k = j at g
    subst k f
    simp only [active,l,r,line,offset,Bool.false_eq_true,↓reduceIte]
    omega

end Twin.Echo
