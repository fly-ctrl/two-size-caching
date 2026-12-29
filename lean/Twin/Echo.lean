import Twin.Clip

/-!
Each original event is followed by R disjoint blocks. A block of d objects
has the word 1,...,d,1,...,d with distinct identities across all blocks.
-/
namespace Twin.Echo
open Line
variable {I : Type} (d R : ℕ)

abbrev Id (I : Type) (d R : ℕ) := I ⊕ ((I × Bool) × Fin R × Fin d)

def step := 1 + R*(d+d)
def start (t : ℕ) := t*step d R
def offset (j : Fin R) (i : Fin d) (v : Bool) :=
  j.val*(d+d) + (if v then d else 0) + i.val + 1

def line (L : Line I) (s : Spec) : Line (Id I d R) where
  atTime := fun (x,v) => match x with
    | .inl i => start d R (L.atTime (i,v))
    | .inr (e,j,i) => start d R (L.atTime e) + offset d R j i v
  size := Sum.elim L.size (fun _ => s.b)

theorem length_eq [Fintype I] :
    Line.length (Id I d R) = start d R (Line.length I) := by
  unfold Line.length Id start step
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  ring

theorem step_pos : 0 < step d R := Nat.add_pos_left (by decide) _

theorem after {t u : ℕ} (h : t < u) : start d R t + step d R ≤ start d R u := by
  unfold start
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem inc : StrictMono (start d R) := fun _ _ a =>
  Nat.mul_lt_mul_of_pos_right a (step_pos d R)

variable {d R}

theorem inside (j : Fin R) (i : Fin d) (v : Bool) :
    0 < offset d R j i v ∧ offset d R j i v < step d R := by
  have e := Nat.mul_le_mul_right (d+d) j.isLt
  rw [Nat.succ_mul] at e
  unfold step offset
  split <;> omega

theorem earlier {i j : Fin R} (h : i < j) (x y : Fin d) (a b : Bool) :
    offset d R i x a < offset d R j y b := by
  have e := Nat.mul_le_mul_right (d+d) h
  rw [Nat.succ_mul] at e
  unfold offset
  split_ifs <;> omega

theorem offset_unique {j k : Fin R} {x y : Fin d} {a b : Bool}
    (q : offset d R j x a = offset d R k y b) : j = k ∧ x = y ∧ a = b := by
  have c : j=k := le_antisymm
    (le_of_not_gt fun h => (earlier h y x b a).ne q.symm)
    (le_of_not_gt fun h => (earlier h x y a b).ne q)
  subst k
  unfold offset at q
  cases a <;> cases b <;> simp [Fin.ext_iff] at q ⊢ <;> omega

theorem separate {t u l r : ℕ} (a : l < step d R) (b : r < step d R)
    (h : start d R t + l = start d R u + r) : t = u ∧ l = r := by
  rcases lt_trichotomy t u with i|i|i
  · have := after d R i
    omega
  · subst u; omega
  have := after d R i
  omega

variable {L : Line I} {s : Spec} [Fintype I] (a : L.Word s)

theorem word (d R : ℕ) (a : L.Word s) : (line d R L s).Word s := by
  constructor
  · rintro (i|⟨e,j,x⟩)
    · exact inc d R (a.order i)
    change start d R _ + offset d R j x false < start d R _ + offset d R j x true
    simp only [offset,Bool.false_eq_true,↓reduceIte]
    omega
  · rintro ⟨i|⟨e,j,x⟩,v⟩
    · rw [length_eq]
      exact inc d R (a.bound (i,v))
    rw [length_eq]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (inside j x v).2 _) (after d R (a.bound e))
  · rintro ⟨i|⟨e,j,x⟩,v⟩ ⟨m|⟨f,k,y⟩,b⟩ h
    · have q := a.unique ((inc d R).injective (show
        start d R (L.atTime (i,v)) = start d R (L.atTime (m,b)) from h))
      cases q
      rfl
    · have q := separate (t:=L.atTime (i,v)) (u:=L.atTime f)
        (step_pos d R) (inside k y b).2 h
      exact ((inside k y b).1.ne q.2).elim
    · have q := separate (t:=L.atTime e) (u:=L.atTime (m,b))
        (inside j x v).2 (step_pos d R) h
      exact ((inside j x v).1.ne' q.2).elim
    have q := separate (t:=L.atTime e) (u:=L.atTime f)
      (inside j x v).2 (inside k y b).2 h
    obtain rfl := a.unique q.1
    obtain ⟨rfl,rfl,rfl⟩ := offset_unique q.2
    rfl
  · rintro (i|j)
    · exact a.sizes i
    exact Or.inr rfl

end Twin.Echo
