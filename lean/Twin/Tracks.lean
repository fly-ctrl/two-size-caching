import Twin.Main

/-!
A fractional witness uses the first ordinary job of each row, following a
column without changing it. Every selected column has a small-size anchor.
-/
namespace Twin
namespace Net
variable {n : ℕ} {N M : Net} {s : Spec} {w u v z : ℕ}

def onTrack (N : Net) (p : N.Pick) (c t : ℕ) (i : N.Id) : Prop :=
  p i = true ∧ (N.job i).i = c ∧ (N.job i).l ≤ t ∧ t < (N.job i).r

structure Tracks (N : Net) (p : N.Pick) (n u v : ℕ) : Prop where
  straight : ∀ i, p i = true → (N.job i).j = (N.job i).i ∧
    1 ≤ (N.job i).i ∧ (N.job i).i ≤ n
  one : ∀ c : Fin n, ∀ t, u ≤ t → t < v → ∃! i, N.onTrack p (c.val+1) t i

def Anchor (N : Net) (p : N.Pick) (n : ℕ) (s : Spec) :=
  ∀ c : Fin n, ∃ i, p i = true ∧ (N.job i).i = c.val+1 ∧ (N.job i).d = s.a

variable {p : N.Pick} {q : M.Pick}

theorem Tracks.join (a : N.Good s w u v) (b : M.Good s w v z)
    (l : N.Tracks p n u v) (r : M.Tracks q n v z) :
    (N.plus M).Tracks (Sum.elim p q) n u z := by
  constructor
  · rintro (i | j)
    · exact l.straight i
    · exact r.straight j
  · intro c t lt gt
    by_cases g : t < v
    · obtain ⟨i,hi,uniq⟩ := l.one c t lt g
      refine ⟨Sum.inl i,hi,?_⟩
      rintro (j|j) h
      · exact congrArg Sum.inl (uniq j h)
      · change M.onTrack q _ t j at h
        exact ((not_le.mpr g) ((b.bounds j).1.trans h.2.2.1)).elim
    · obtain ⟨i,hi,uniq⟩ := r.one c t (le_of_not_gt g) gt
      refine ⟨Sum.inr i,hi,?_⟩
      rintro (j|j) h
      · change N.onTrack p _ t j at h
        exact (g (h.2.2.2.trans_le (a.bounds j).2.2)).elim
      · exact congrArg Sum.inr (uniq j h)

theorem Anchor.left (a : N.Anchor p n s) (q : M.Pick) :
    (N.plus M).Anchor (Sum.elim p q) n s := by
  intro c
  obtain ⟨i,h⟩ := a c
  exact ⟨Sum.inl i,h⟩

theorem Anchor.right (b : M.Anchor q n s) (p : N.Pick) :
    (N.plus M).Anchor (Sum.elim p q) n s := by
  intro c
  obtain ⟨i,h⟩ := b c
  exact ⟨Sum.inr i,h⟩

end Net

namespace Track
variable {n : ℕ} (s : Spec) (t : ℕ) (M : Finset (Fin n))

def single (B : Bundle n) : B.Pick := fun i => decide (i.2.val = 0)

theorem single_eq {B : Bundle n} (i : B.net.Id) : single B i = true ↔ i.2.val = 0 :=
  decide_eq_true_iff

theorem first_unique {B : Bundle n} (i j : B.net.Id)
    (a : single B i = true) (b : single B j = true) (e : i.1 = j.1) : i = j := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i = j at e
  subst j
  have hi : u.val = 0 := (single_eq _).mp a
  have hj : v.val = 0 := (single_eq _).mp b
  rw [Fin.ext (hi.trans hj.symm)]

theorem check_tracks : (check s n t).net.Tracks (single (check s n t)) n t (t+s.y) := by
  constructor
  · intro i _
    exact ⟨rfl, Nat.succ_pos _, i.1.isLt⟩
  · intro v u ht hu
    let i : (check s n t).net.Id := ⟨v,⟨0,s.h_pos⟩⟩
    have hi : single (check s n t) i = true := (single_eq _).mpr rfl
    refine ⟨i, ⟨hi,rfl,ht,hu⟩, ?_⟩
    intro j hj
    exact first_unique _ _ hj.1 hi (Fin.ext (Nat.succ.inj hj.2.1))

open Gate
def gatePick : (Gate.net s M t).Pick :=
  Sum.elim (Sum.elim (single (first s M t)) (single (last s M t))) (fun _ => false)

theorem first_pos (v : Fin n) : 0 < (first s M t).num v := by
  have g := s.h_pos
  have h : 1 < s.m := by
    by_contra! e
    have le := Nat.mul_le_mul_left s.a e
    rw [s.a_mul_m, Nat.mul_one] at le
    have := s.b_le
    have := s.hab
    omega
  unfold first
  simp only
  split <;> omega

theorem last_pos (v : Fin n) : 0 < (last s M t).num v := by
  have := s.m_pos
  have := s.h_pos
  unfold last
  simp only
  split <;> omega

theorem gate_tracks :
    (Gate.net s M t).Tracks (gatePick s t M) n t (finish s t) := by
  constructor
  · rintro ((i|i)|i) h
    · exact ⟨rfl, Nat.succ_pos _, i.1.isLt⟩
    · exact ⟨rfl, Nat.succ_pos _, i.1.isLt⟩
    · exact (Bool.false_ne_true h).elim
  · intro v u lo hi
    by_cases g : u < mid s M t v
    · let i : (first s M t).net.Id := ⟨v,⟨0,first_pos s t M v⟩⟩
      have f : single (first s M t) i = true := (single_eq _).mpr rfl
      refine ⟨.inl (.inl i),⟨f,rfl,lo,g⟩,?_⟩
      rintro ((j|j)|j) h
      · have e := first_unique (B:=first s M t) j i h.1 f (Fin.ext (Nat.succ.inj h.2.1))
        rw [e]
      · have e : j.1 = v := Fin.ext (Nat.succ.inj h.2.1)
        have l : mid s M t j.1 ≤ u := h.2.2.1
        rw [e] at l
        omega
      · exact (Bool.false_ne_true h.1).elim
    · let i : (last s M t).net.Id := ⟨v,⟨0,last_pos s t M v⟩⟩
      have f : single (last s M t) i = true := (single_eq _).mpr rfl
      refine ⟨.inl (.inr i),⟨f,rfl,le_of_not_gt g,hi⟩,?_⟩
      rintro ((j|j)|j) h
      · have e : j.1 = v := Fin.ext (Nat.succ.inj h.2.1)
        have l : u < mid s M t j.1 := h.2.2.2
        rw [e] at l
        omega
      · have e := first_unique (B:=last s M t) j i h.1 f (Fin.ext (Nat.succ.inj h.2.1))
        rw [e]
      · exact (Bool.false_ne_true h.1).elim

theorem empty_anchor : (Gate.net s (∅ : Finset (Fin n)) t).Anchor
    (gatePick s t ∅) n s := by
  intro v
  let i : (last s ∅ t).net.Id := ⟨v,⟨0,last_pos s t ∅ v⟩⟩
  have f : single (last s ∅ t) i = true := (single_eq _).mpr rfl
  refine ⟨.inl (.inr i),f,rfl,?_⟩
  change ((last s (∅ : Finset (Fin n)) t).task v).d = _
  simp [last]

open Sequence

def mask (s : Spec) (t : ℕ) : (A : Tests n) → (build s t A).Pick
  | [] => single (check s n t)
  | M::A => Sum.elim (single (check s n t))
      (Sum.elim (gatePick s (t+s.y) M) (mask s (advance s t) A))

theorem tracks (A : Tests n) :
    (build s t A).Tracks (mask s t A) n t (terminal s t A) := by
  induction A generalizing t with
  | nil => rw [terminal_nil]; exact check_tracks _ _
  | cons M A ih =>
    rw [terminal_cons]
    have h := Gate.pos s (t+s.y)
    have g := Sequence.ends s (advance s t) A
    have gg := Gate.good s M (t+s.y)
    have q := Sequence.good s (advance s t) A
    exact Net.Tracks.join (check.good _ _ _) (gg.join q h.le g.le) (check_tracks s t)
      (Net.Tracks.join gg q (gate_tracks s (t+s.y) M) (ih _))

theorem anchor (A : Tests n) (h : ∅ ∈ A) :
    (build s t A).Anchor (mask s t A) n s := by
  induction A generalizing t with
  | nil => simp at h
  | cons M A ih =>
    apply Net.Anchor.right (N := (check s n t).net) (M := (Gate.net s M (t+s.y)).plus
      (build s (advance s t) A)) (p := single (check s n t))
        (q := Sum.elim (gatePick s (t+s.y) M) (mask s (advance s t) A))
    rcases List.mem_cons.mp h with e|g
    · subst M
      exact Net.Anchor.left (empty_anchor s (n:=n) (t+s.y)) (mask s _ A)
    · exact Net.Anchor.right (ih _ g) (gatePick s (t+s.y) M)

end Track
end Twin
