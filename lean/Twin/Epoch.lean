import Twin.Cohesion

/-! An old pair and the new pair may both be present. During a reset,
only the pairs older than the last arrival move to the early slots. -/
namespace Twin.Calendar
open Net Finset
variable (N : Net)

def aged (c t l : ℕ) := ∃ d : Fin (t+1), l < d.val ∧ 0 < offer N c d.val
instance (c t l : ℕ) : Decidable (aged N c t l) := by unfold aged; infer_instance

def group (c t l : ℕ) :=
  if aged N c t l then if 0 < offer N c t then 2 else 0 else 6

variable {N} {s : Spec} {n w T c t l j : ℕ}

theorem at_birth (N : Net) (c t : ℕ) : group N c t t = 6 := by
  have h : ¬ aged N c t t := by rintro ⟨d,p,_⟩; omega
  simp [group,h]

theorem age_le (N : Net) (c t l : ℕ) : group N c t l ≤ 6 := by
  unfold group; split_ifs <;> omega

theorem at_stop (N : Net) (s : Spec) (c l : ℕ) (b : Bool) :
    let o := old (mode N s) c (l+s.y) b
    (o = group N c (l+s.y) l ∧ (o=0 ∨ o=2)) ∨
    (o=(if b then 9 else 8) ∧ group N c (l+s.y) l=6) := by
  have hy := s.hy
  have f : (∃ d : Fin (l+s.y+1), l+s.y < d.val+s.y ∧ 0 < offer N c d.val) ↔
      aged N c (l+s.y) l := by
    unfold aged
    simp only [Nat.add_lt_add_iff_right]
  dsimp only [old,mode,group]
  by_cases g : 0 < offer N c (l+s.y)
  · have h : aged N c (l+s.y) l :=
      ⟨⟨l+s.y,by omega⟩,by dsimp;omega,g⟩
    simp [g,h]
  by_cases e : aged N c (l+s.y) l <;> simp only [f,g,e,↓reduceIte] <;> simp

theorem offer_some (a : ∀ i, Street n (N.job i)) (h : 0 < offer N c t) :
    ∃ i, shifts (N.job i) ∧ (N.job i).r = t ∧ (N.job i).j=10*c+3 := by
  by_contra! r
  have e : offer N c t = 0 := by
    unfold offer landed
    apply eval_zero
    intro i
    apply if_neg
    rintro ⟨d,e⟩
    apply r i _ d e
    rcases a i with ⟨v,_,_,_,z⟩ | ⟨v,_,_,f,_⟩
    · omega
    unfold shifts;omega
  omega

theorem offer_one (a : N.Good s w 0 T) (i : N.Id) (g : (N.job i).r=t) (b : (N.job i).j=10*c+3) :
    0 < offer N c t := by
  apply lt_of_lt_of_le (s.pos (a.sizes i))
  unfold offer landed eval
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [g,b]

theorem aged_step (h : offer N c (t+1)=0) :
    aged N c (t+1) l ↔ aged N c t l := by
  constructor
  · rintro ⟨d,g,a⟩
    have z : d.val ≠ t+1 := by intro e;rw [e,h] at a;omega
    exact ⟨⟨d.val,by omega⟩,g,a⟩
  rintro ⟨d,g,a⟩
  exact ⟨⟨d.val,by omega⟩,g,a⟩

theorem clean_day (h : offer N c (t+1) = 0) (l : ℕ) :
    (group N c t l = 6 ∧ group N c (t+1) l = 6) ∨
    (group N c t l ≤ 2 ∧ group N c (t+1) l = 0) := by
  simp only [group,aged_step h,h]
  split_ifs <;> omega

variable {i : N.Id}
theorem active_shift (a : ∀ j, Street n (N.job j)) (g : Orderly s N)
    (ok : N.Good s w 0 T) (b : on (N.job i) t) (u : shifts (N.job i)) (h : t < l+s.y) (c : ℕ) :
    group N c t l = 6 := by
  have p : ¬ aged N c t l := by
    rintro ⟨d,x,y⟩
    obtain ⟨j,f,e,_⟩ := offer_some a y
    have m := g j i
    have r := m.2 f u
    have z := b.1
    have w := b.2
    by_cases v : (N.job j).r ≤ (N.job i).l
    · have := r v;omega
    have dpos := (ok.bounds j).2.1
    have e' := m.1 ((N.job j).r-1) (by unfold on;omega) (by unfold on;omega)
      (Or.inr (.inl f))
    unfold synced at e'
    omega
  rw [group,if_neg p]

end Twin.Calendar
