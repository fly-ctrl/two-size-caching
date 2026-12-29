import Twin.RightEnd

/-! A single interval can pass through an arbitrary number of dates.
All inequalities are summed for the very same selection. -/
namespace Twin.Calendar
open Net Finset

def left (e : Job) (r t : ℕ) :=
  if e.l ≤ t ∧ t < e.r ∧ e.i ≤ 10*r+5 then e.d else 0
def step (e : Job) (r t : ℕ) :=
  if e.r=t ∧ e.j=10*r+3 then e.d else 0

variable {s : Spec} {n r t : ℕ} {m : Mode} {N : Net} {e : Job}

theorem plain_step (a : Way s n m e) (b : e.l < e.r) (d : s.y ≤ t) (g : ordinary m r t) :
    left e r t + atHead e r t false + live e (t-1) ≤
    cut e t (10*r+6) + left e r (t-1) + step e r t ∧
    left e r t + (atHead e r t false + atHead e r t true) + live e (t-1) ≤
    cut e t (10*r+7) + left e r (t-1) + step e r t := by
  have hy := s.hy
  unfold left live cut visible step atHead bit
  simp only [Bool.false_eq_true,↓reduceIte]
  rcases a with ((⟨x,_,_,i,j⟩|⟨x,_,_,i,j⟩)|⟨x,v,w,_,_,rfl⟩)
  · grind (splits := 24)
  · grind (splits := 24)
  dsimp only [tagJob,bit]
  have h : x=r → v+s.y=t → old m x (v+s.y) w = if w then 9 else 8 := by
    intro q p; rw [q,p,old_plain g]
  have := old_small m x (v+s.y) w
  cases w <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 24)

theorem stale_step (a : Way s n m e) (b : e.l < e.r) (d : s.y ≤ t) (r : ℕ) :
    left e r t + live e (t-1) ≤
    cut e t (10*r+6) + left e r (t-1) + step e r t +
       (atHead e r (t-s.y) false + atHead e r (t-s.y) true) := by
  have hy := s.hy
  unfold left live cut visible step atHead bit
  simp only [Bool.false_eq_true,↓reduceIte]
  rcases a with ((⟨x,_,_,i,j⟩|⟨x,_,_,i,j⟩)|⟨x,v,w,_,_,rfl⟩)
  · grind (splits := 24)
  · grind (splits := 24)
  dsimp only [tagJob,bit]
  have := old_small m x (v+s.y) w
  cases w <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 24)

variable (a : ∀ i, Way s n m (N.job i)) (b : ∀ i, (N.job i).l < (N.job i).r) (d : s.y ≤ t)
    (p : N.Pick)
include a b d

theorem new_plain (g : ordinary m r t) :
    front N p r t + mark N p r t false + N.level p (t-1) ≤
    N.load p t (10*r+6) + front N p r (t-1) + landed N p r t := by
  unfold front mark level load landed eval
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : p i = true
  · simp only [c,↓reduceIte]
    exact (plain_step (a i) (b i) d g).1
  simp [c]

theorem old_plain_bound (g : ordinary m r t) :
    front N p r t + pair N p r t + N.level p (t-1) ≤
    N.load p t (10*r+7) + front N p r (t-1) + landed N p r t := by
  unfold front pair mark level load landed eval
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : p i = true
  · simp only [c,↓reduceIte]
    exact (plain_step (a i) (b i) d g).2
  simp [c]

theorem new_stale (r : ℕ) :
    front N p r t + N.level p (t-1) ≤
    N.load p t (10*r+6) + front N p r (t-1) + landed N p r t + pair N p r (t-s.y) := by
  unfold front pair mark level load landed eval
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : p i = true
  · simp only [c,↓reduceIte]
    exact stale_step (a i) (b i) d r
  simp [c]

end Twin.Calendar
