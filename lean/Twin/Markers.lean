import Twin.Epoch

namespace Twin.Calendar
open Net
variable (N : Net)

def atom (t : ℕ) (e : Job) :=
  if e.i%10=4 then if t=e.l then e.i else if t=e.r then e.j else (e.i/10)*10
  else if e.i%10=5 then if t=e.r then e.j else e.i
  else (e.i/10)*10 + group N (e.i/10) t e.l

def agree (x y z w : ℕ) := (x<y ↔ z<w) ∧ (x=y ↔ z=w)

theorem swap_agree {x y z w : ℕ} (h : agree x y z w) : agree y x w z := by
  unfold agree at *; omega

variable {N} {s : Spec} {n w T t c d l u : ℕ} {e : Job} {m : Mode}

theorem atom_tag (N : Net) (s : Spec) (m : Mode) (c l t : ℕ) (b : Bool) :
    atom N t (tagJob s m c l b) = 10*c+group N c t l := by
  unfold atom
  have p : 6 ≤ bit b ∧ bit b ≤ 7 := by unfold bit; split <;> omega
  dsimp only [tagJob]
  erw [if_neg (by omega),if_neg (by omega),show (10*c+bit b)/10=c by omega,Nat.mul_comm c 10]

theorem atom_flat (h : e.i=10*c+5) (g : e.j=10*c+1) :
    atom N t e = 10*c+(if t=e.r then 1 else 5) := by
  unfold atom
  rw [h,g,if_neg (by omega),if_pos (by omega)]
  split <;> rfl

theorem atom_move (h : e.i=10*(c+1)+4) (g : e.j=10*c+3) :
    atom N t e = 10*c+(if t=e.l then 14 else if t=e.r then 3 else 10) := by
  unfold atom
  rw [h,g,if_pos (by omega)]
  split_ifs <;> omega

structure Aligned (s : Spec) (n T : ℕ) (N : Net) : Prop where
  street : ∀ i, Street n (N.job i)
  good : N.Good s (width n) 0 T
  synch : Orderly s N

namespace Aligned
variable (a : Aligned s n T N)
include a

theorem arrived (g : 0 < offer N c (t+1)) :
    ∃ i, shifts (N.job i) ∧ on (N.job i) t ∧ (N.job i).r=t+1 := by
  obtain ⟨i,f,d,_⟩ := offer_some a.street g
  have := a.good.bounds i
  exact ⟨i,f,by unfold on;omega,d⟩

theorem ends (g : 0 < offer N c (t+1)) {i : N.Id} (h : on (N.job i) t) :
    (N.job i).r=t+1 := by
  obtain ⟨j,f,b,d⟩ := a.arrived g
  exact ((a.synch i j).1 _ h b (Or.inr (.inr f))).2.trans d

theorem exchange (g : 0 < offer N c (t+1)) (p : l ≤ t) (q : t < l+s.y) :
    group N c t l=6 ∧ group N c (t+1) l=2 := by
  obtain ⟨i,f,h,_⟩ := a.arrived g
  have b : aged N c (t+1) l := ⟨⟨t+1,by omega⟩,Nat.lt_succ_of_le p,g⟩
  exact ⟨active_shift a.street a.synch a.good h f q _,by rw [group,if_pos b,if_pos g]⟩

theorem groups (p : l ≤ t) (q : t < l+s.y) (x : u ≤ t) (y : t < u+s.y) :
    agree (10*c+group N c t l) (10*d+group N d t u)
      (10*c+group N c (t+1) l) (10*d+group N d (t+1) u) := by
  unfold agree
  by_cases e : c=d
  · subst d
    rcases Nat.eq_zero_or_pos (offer N c (t+1)) with h|h
    · have b := clean_day h l
      have f := clean_day h u
      have z : group N c t l ≤ 2 → group N c t u ≤ 2 → group N c t l = group N c t u := by
        unfold group
        split_ifs <;> omega
      grind
    have := a.exchange h p q
    have := a.exchange h x y
    omega
  have := age_le N c t l
  have := age_le N d t u
  have := age_le N c (t+1) l
  have := age_le N d (t+1) u
  omega

end Aligned
end Twin.Calendar
