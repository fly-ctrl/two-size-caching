import Twin.ServiceCut

namespace Twin
def Number.duo (m n : ℕ) : Number (Fin m × Fin n) where
  code i := i.1.val*n+i.2.val
  bound i := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    simpa using Rank.radix (b:=0) i.1.isLt i.2.isLt
  unique := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    change i.val*n+j.val=k.val*n+l.val at e
    rcases lt_trichotomy i k with h|rfl|h
    · have := Rank.radix (b:=l.val) h j.isLt
      omega
    · exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel e))
    · have := Rank.radix (b:=j.val) h l.isLt
      omega

namespace Calendar

/-- The value at (q,t) specifies the slot of old markers on date t.
Any value other than 0 or 2 is interpreted as an ordinary date. -/
abbrev Mode := ℕ → ℕ → ℕ

def ordinary (m : Mode) (r t : ℕ) := m r t ≠ 0 ∧ m r t ≠ 2
def old (m : Mode) (r t : ℕ) (z : Bool) : ℕ :=
  if m r t = 0 then 0 else if m r t = 2 then 2 else if z then 9 else 8

def bit (z : Bool) := if z then 7 else 6

def tagJob (s : Spec) (m : Mode) (r t : ℕ) (z : Bool) : Job :=
  ⟨t,10*r+bit z,t+s.y,10*r+old m r (t+s.y) z,s.b⟩

def width (n : ℕ) := 10*(n+1)+9

def tags (s : Spec) (n T : ℕ) (m : Mode) : Net where
  Id := (Fin (n+1) × Fin (T+1-s.y)) × Bool
  job := fun i => tagJob s m (i.1.1.val+1) i.1.2.val i.2
  num := (Number.duo _ _).events

def cover (s : Spec) (n T : ℕ) (m : Mode) (N : Net) : Net :=
  N.plus (tags s n T m)

def Street (n : ℕ) (e : Job) :=
  (∃ r, 1 ≤ r ∧ r ≤ n+1 ∧ e.i = 10*r+5 ∧ e.j = 10*r+1) ∨
  (∃ r, 1 ≤ r ∧ r ≤ n ∧ e.i = 10*(r+1)+4 ∧ e.j = 10*r+3)

def Way (s : Spec) (n : ℕ) (m : Mode) (e : Job) :=
  Street n e ∨ ∃ r t z, 1 ≤ r ∧ r ≤ n+1 ∧ e = tagJob s m r t z

variable {s : Spec} {n T r t : ℕ} {N : Net} {m : Mode}

theorem old_range (m : Mode) (r t : ℕ) (z : Bool) :
    old m r t z = 0 ∨ old m r t z = 2 ∨
    (if z then old m r t z = 9 else old m r t z = 8) := by
  unfold old
  split_ifs <;> simp_all

theorem old_small (m : Mode) (r t : ℕ) (z : Bool) : old m r t z ≤ 9 := by
  unfold old; split_ifs <;> omega

theorem old_plain (h : ordinary m r t) (z : Bool) :
    old m r t z = if z then 9 else 8 := by simp [old, h.1,h.2]

theorem tags_good (s : Spec) (n T : ℕ) (m : Mode) :
    (tags s n T m).Good s (width n) 0 T := by
  constructor
  · rintro ⟨⟨i,j⟩,z⟩
    change 0 ≤ j.val ∧ j.val < j.val+s.y ∧ j.val+s.y ≤ T
    have := s.hy
    omega
  · rintro ⟨⟨i,j⟩,z⟩
    have := old_small m (i.val+1) (j.val+s.y) z
    have : bit z ≤ 7 := by unfold bit; split <;> omega
    change 10*(i.val+1)+bit z ≤ width n ∧ 10*(i.val+1)+old m (i.val+1) (j.val+s.y) z ≤ width n
    unfold width; omega
  · exact fun i => Or.inr rfl
  · rintro ⟨⟨i,j⟩,z⟩
    change j.val+s.y-j.val=s.time s.b
    simp

theorem tags_count (s : Spec) (n T : ℕ) (m : Mode) :
    (tags s n T m).count = (n+1)*(T+1-s.y)*2 := by
  unfold tags Net.count
  simp

theorem cover_good (a : N.Good s (width n) 0 T) :
    (cover s n T m N).Good s (width n) 0 T := a.plus (tags_good _ _ _ _)

theorem way (a : ∀ i, Street n (N.job i)) :
    ∀ i, Way s n m ((cover s n T m N).job i) := by
  rintro (i|⟨⟨i,j⟩,z⟩)
  · exact Or.inl (a i)
  exact Or.inr ⟨i.val+1,j.val,z,by omega,by omega,rfl⟩

def idx (s : Spec) (m : Mode) (N : Net) {n T r t : ℕ} (l : 1 ≤ r)
    (h : r ≤ n+1) (u : t+s.y ≤ T) (z : Bool) : (cover s n T m N).Id :=
  .inr ((⟨r-1,by omega⟩,⟨t,by omega⟩),z)

theorem idx_job (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T) (z : Bool) :
    (cover s n T m N).job (idx s m N l h u z) = tagJob s m r t z := by
  change tagJob s m (r-1+1) t z = _
  rw [Nat.sub_add_cancel l]

theorem idx_unique (a : ∀ i, Street n (N.job i)) (l : 1 ≤ r) (h : r ≤ n+1)
    (u : t+s.y ≤ T) (z : Bool) (i : (cover s n T m N).Id)
    (eq : ((cover s n T m N).job i).i = 10*r+bit z)
    (day : ((cover s n T m N).job i).l = t) : i = idx s m N l h u z := by
  rcases i with i|⟨⟨i,j⟩,w⟩
  · change (N.job i).i = _ at eq
    rcases a i with ⟨v,_,_,b,_⟩|⟨v,_,_,b,_⟩ <;> unfold bit at eq <;> split at eq <;> omega
  change 10*(i.val+1)+bit w = _ at eq
  change j.val = t at day
  have g : i.val+1 = r ∧ w = z := by cases w <;> cases z <;> simp [bit] at * <;> omega
  exact congrArg Sum.inr (Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext day)) g.2)

end Calendar
end Twin
