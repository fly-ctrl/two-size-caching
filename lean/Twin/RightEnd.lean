import Twin.MarkMoney

/-! Charge each priced date to an actual request. -/
namespace Twin.Calendar
open Net Finset

def atHead (e : Job) (r t : ℕ) (z : Bool) :=
  if e.l=t ∧ e.i=10*r+bit z then e.d else 0
def live (e : Job) (t : ℕ) :=
  if e.l ≤ t ∧ t < e.r then e.d else 0
def cut (e : Job) (t c : ℕ) := if visible e t c then e.d else 0

variable {s : Spec} {n T t C : ℕ} {m : Mode} {N : Net} {e : Job}

theorem last_new (a : Way s n m e) (b : e.l < e.r) (g : ordinary m (n+1) t) :
    live e t + (if s.y ≤ t then atHead e (n+1) (t-s.y) false +
      atHead e (n+1) (t-s.y) true else 0) ≤
    cut e t (10*(n+1)+6) + atHead e (n+1) t true := by
  have hy := s.hy
  unfold live atHead cut visible bit
  simp only [Bool.false_eq_true,↓reduceIte]
  rcases a with ((⟨x,_,_,i,j⟩|⟨x,_,_,i,j⟩)|⟨x,v,w,_,_,rfl⟩)
  · grind
  · grind
  dsimp only [tagJob,bit]
  have h : x = n+1 → v+s.y=t → old m x (v+s.y) w = if w then 9 else 8 := by
    intro q p; rw [q,p,old_plain g]
  have := old_small m x (v+s.y) w
  cases w <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> grind

theorem last_old (a : Way s n m e) (b : e.l < e.r) (g : ordinary m (n+1) (t+s.y)) :
    live e (t+s.y) + atHead e (n+1) t false + atHead e (n+1) t true ≤
    cut e (t+s.y) (10*(n+1)+7) := by
  have hy := s.hy
  unfold live atHead cut visible bit
  simp only [Bool.false_eq_true,↓reduceIte]
  rcases a with ((⟨x,_,_,i,j⟩|⟨x,_,_,i,j⟩)|⟨x,v,w,_,_,rfl⟩)
  · grind
  · grind
  dsimp only [tagJob,bit]
  have h : x = n+1 → v=t → old m x (v+s.y) w = if w then 9 else 8 := by
    intro q p; rw [q,p,old_plain g]
  cases w <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> grind

variable (a : ∀ i, Street n (N.job i)) (b : N.Good s (width n) 0 T)
    {f : (All s n T m N).Pick}
    (q : ((All s n T m N).splitLine (width n)).Possible true f (C+s.b))
    (o : ∀ t, ordinary m (n+1) t)
include a b q o

theorem tail_new (d : t+s.y ≤ T) :
    (All s n T m N).level f t +
      (if s.y ≤ t then pair (All s n T m N) f (n+1) (t-s.y) else 0)
    ≤ C + mark (All s n T m N) f (n+1) t true := by
  apply le_trans _ (Nat.add_le_add_right (new_limit a b q (r:=n+1) (by omega) le_rfl d) _)
  have y (i : (All s n T m N).Id) := last_new (way a i) ((cover_good b).bounds i).2.1 (o t)
  split
  · next ht =>
      unfold level pair mark load eval
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases g : f i = true
      · simp only [g,↓reduceIte]
        simpa only [ht,↓reduceIte,live,cut,atHead,All] using y i
      simp [g]
  next ht =>
    rw [add_zero]
    unfold level mark load eval
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases g : f i = true
    · simp only [g,↓reduceIte]
      simpa only [if_neg ht,add_zero,live,cut,atHead,All] using y i
    simp [g]

theorem tail_old (d : t+s.y < T) :
    (All s n T m N).level f (t+s.y) + mark (All s n T m N) f (n+1) t true ≤ C := by
  have z := old_limit a b q (r:=n+1) (by omega) le_rfl d.le (o _)
  apply Nat.le_of_add_le_add_right
  apply le_trans _ z
  rw [add_right_comm]
  unfold level mark load eval
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases g : f i = true
  · simp only [g,↓reduceIte]
    exact last_old (way a i) ((cover_good b).bounds i).2.1 (o _)
  simp [g]

theorem tail (w : s.y+s.y ≤ T) :
    Tail s.y T C ((All s n T m N).level f)
      (fun t => mark (All s n T m N) f (n+1) t false)
      (fun t => mark (All s n T m N) f (n+1) t true) := by
  refine ⟨w,?_,?_,fun _ d => tail_old a b q o d⟩
  · intro t d
    simpa [not_le.mpr d] using tail_new a b q o (t:=t) (by omega)
  intro t d
  simpa only [Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel,pair,← add_assoc]
    using tail_new a b q o d

end Twin.Calendar
