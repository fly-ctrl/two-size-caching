import Twin.MarkSet

namespace Twin.Calendar
open Finset
variable (N : Net) (p : N.Pick)

def mark (r t : ℕ) (z : Bool) :=
  N.eval p fun e => if e.l=t ∧ e.i=10*r+bit z then e.d else 0
def pair (r t : ℕ) := mark N p r t false + mark N p r t true
def front (r t : ℕ) :=
  N.eval p fun e => if e.l ≤ t ∧ t < e.r ∧ e.i ≤ 10*r+5 then e.d else 0
def landed (r t : ℕ) :=
  N.eval p fun e => if e.r=t ∧ e.j=10*r+3 then e.d else 0

def book (r : ℕ) : Log := ⟨front N p r,fun t => mark N p r t false,pair N p r⟩

variable {s : Spec} {n T r t C : ℕ} {m : Mode} {N p}

theorem mark_divisible (a : ∀ i, Way s n m (N.job i)) (r t : ℕ) (z : Bool) :
    s.b ∣ mark N p r t z := by
  apply dvd_sum
  intro i _
  have f := a i
  dsimp only
  split_ifs
  all_goals try exact dvd_zero _
  rcases f with ((⟨x,_,_,e,_⟩|⟨x,_,_,e,_⟩)|⟨x,u,w,_,_,e⟩)
  · unfold bit at *; split_ifs at * <;> omega
  · unfold bit at *; split_ifs at * <;> omega
  rw [e]; exact dvd_refl _

theorem book_divisible (a : ∀ i, Way s n m (N.job i)) (r t : ℕ) :
    s.b ∣ (book N p r).p t ∧ s.b ∣ (book N p r).e t :=
  ⟨mark_divisible a r t false,dvd_add (mark_divisible a r t false)
     (mark_divisible a r t true)⟩

theorem no_end (a : ∀ i, Way s n m (N.job i)) (r : ℕ) (i : N.Id) :
    (N.job i).j ≠ 10*r+6+1 := by
  rcases a i with ((⟨x,_,_,_,e⟩|⟨x,_,_,_,e⟩)|⟨x,u,w,_,_,e⟩)
  · omega
  · omega
  have f := old_range m x (u+s.y) w
  rw [e]; dsimp only [tagJob]; split at f <;> omega

abbrev All (s : Spec) (n T : ℕ) (m : Mode) (N : Net) := cover s n T m N
variable (a : ∀ i, Street n (N.job i)) (b : N.Good s (width n) 0 T)
    {f : (All s n T m N).Pick}
    (q : ((All s n T m N).splitLine (width n)).Possible true f (C+s.b))

theorem first_end (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T)
    (g : ordinary m r (t+s.y)) (i : (All s n T m N).Id)
    (eq : ((All s n T m N).job i).j = 10*r+7+1)
    (day : ((All s n T m N).job i).r = t+s.y)
    (street : ∀ i, Street n (N.job i)) : i = idx s m N l h u false := by
  unfold All at eq day i
  apply idx_unique street
  all_goals
    rcases way street (s:=s) (m:=m) i with ((⟨x,_,_,_,e⟩|⟨x,_,_,_,e⟩)|⟨x,v,w,_,_,e⟩)
    · omega
    · omega
    rw [e] at eq day ⊢
    simp only [tagJob] at eq day ⊢
    have := old_small m x (v+s.y) w
    have h₁ : x=r := by omega
    have h₂ : v=t := by omega
    subst x v
    all_goals rw [old_plain g] at eq
    all_goals cases w <;> simp [bit] at eq ⊢

include a in
theorem mark_single (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T) (z : Bool) :
    mark (All s n T m N) f r t z =
    (All s n T m N).paid f (idx s m N l h u z) := by
  unfold mark Net.eval
  rw [sum_eq_single (idx s m N l h u z)]
  · simp only [Net.paid,All,idx_job,tagJob,and_self,↓reduceIte]
  · intro i _ ne
    have g : ¬ (((All s n T m N).job i).l=t ∧
        ((All s n T m N).job i).i=10*r+bit z) :=
      fun e => ne (idx_unique a l h u z i e.2 e.1)
    simp [g]
  · simp

include a b q in
theorem new_limit (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T) :
    (All s n T m N).load f t (10*r+6) ≤ C := by
  apply (cover_good b).start_row (idx s m N l h u true)
  · rw [idx_job]; rfl
  · rw [idx_job]; rfl
  · rw [idx_job]; exact q
  exact fun i => Or.inl (no_end (way a) r i)

include a b q in
theorem old_limit (l : 1 ≤ r) (h : r ≤ n+1) (u : t+s.y ≤ T)
    (g : ordinary m r (t+s.y)) :
    (All s n T m N).load f (t+s.y) (10*r+7) ≤ C + mark (All s n T m N) f r t false := by
  rw [mark_single a l h u]
  apply (cover_good b).stop_row
  · rw [idx_job]; rfl
  · rw [idx_job]; simp [tagJob,old_plain g]
  · rw [idx_job]; exact q
  exact fun i e d => first_end l h u g i e d a

end Twin.Calendar
