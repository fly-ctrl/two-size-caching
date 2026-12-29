import Twin.Grouped

namespace Twin.Band
open Row Net RankPath Sequence Series
variable {n k : ℕ} {s : Spec} {A D : Fin k ↪o Fin n}
variable {H U : Tests n}

theorem prepend (ok : Compatible (selected A) H) (ne : H ≠ [])
    (move : ∀ i, A i ≤ D i) (tail : Alloc s D U) : Alloc s A (H ++ U) := by
  induction H with
  | nil => contradiction
  | cons M H ih =>
    rw [List.cons_append]
    have test := ok M List.mem_cons_self
    by_cases e : H = []
    · subst H
      exact step test move tail
    have rest : Compatible (selected A) H := fun m q => ok m (List.mem_cons_of_mem _ q)
    exact step test (fun _ => le_rfl) (ih rest e)

variable {F : ℕ → Graph n} {r : ℕ}

theorem traverse (X : ℕ → Fin k ↪o Fin n)
    (a : ∀ t < r, ∀ i j, i < j → F t (X t i) (X t j) = false)
    (m : ∀ t, t+1 < r → ∀ i, X t i ≤ X (t+1) i) (s : Spec) (l b : ℕ)
    (le : l+b ≤ r) : Alloc s (X l) (blocks s F k l b) := by
  induction b generalizing l with
  | zero => exact empty
  | succ b ih =>
    rw [blocks]
    have f := (RankPath.free (F l) (X l)).mpr (a l (by omega))
    have c : Compatible (selected (X l)) (Reduction.tests s (F l) k) := f.ok.copies _
    have g := nonempty s k (F l)
    by_cases h : b = 0
    · subst b
      exact prepend c g (fun _ => le_rfl) empty
    exact prepend c g (m l (by omega)) (ih (l+1) (by omega))

def Static {I : Type} [Fintype I] (L : Line I) (s : Spec) (C Z : ℕ) :=
  ∃ p addr, L.Fits p C ∧ L.Fixed p C addr ∧ Z ≤ L.value s p

theorem aligned (s : Spec) (F : ℕ → Graph n) (k r : ℕ) (hr : 0 < r) :
    Has s F k r ↔ Static (route s F k r) s (k*s.L) (score s F k r) := by
  constructor
  · intro q
    obtain ⟨X,a,m⟩ := (RankPath.iff s hr).mp q
    obtain ⟨p,_,x,w,_,d⟩ := traverse X a m s 0 r (by omega) 0
    have g := valid s F k r
    obtain ⟨i,z⟩ := (g.packed_iff p).mp w
    rw [← Series.area,Nat.mul_le_mul_left_iff s.scale_pos] at z
    exact ⟨p,_,(g.split_fit _).mp i,d.fixed g.ordered,z⟩
  · rintro ⟨p,_,i,_,z⟩
    exact (path_iff s F k r hr).mpr ⟨p,i,z⟩

end Twin.Band
