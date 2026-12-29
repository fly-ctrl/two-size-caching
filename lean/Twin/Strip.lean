import Twin.Stack

namespace Twin.Calendar
open Net Finset

variable {s : Spec} {n u v d q i j r : ℕ}

theorem lane_block (h : s.size d) (eq : u+q*s.time d=v) (lt : u < v)
    (g : Street n ⟨u,i,v,j,d⟩) : Block s n (lane d i j u (s.time d) q) u v := by
  have a : 0 < s.time d := by
    rcases h with rfl|rfl <;> simp [s.hx,s.hy]
  refine ⟨⟨bounds_lane a eq,?_,fun _ => h,?_⟩,?_,lt⟩
  · intro k
    change i ≤ width n ∧ j ≤ width n
    unfold width
    unfold Street at g; dsimp only at g
    rcases g with ⟨x,_,_,e,f⟩|⟨x,_,_,e,f⟩ <;> omega
  · intro k
    change u+(k.val+1)*s.time d-(u+k.val*s.time d)=s.time d
    rw [add_mul,one_mul];omega
  intro k
  exact g

theorem lane_route (h : s.size d) (eq : u+q*s.time d=v) (lt : u < v)
    (g : Street n ⟨u,i,v,j,d⟩) :
    Route (lane d i j u (s.time d) q) d u v (single (i/10) d) (single (j/10) d) := by
  have a : 0 < s.time d := by
    rcases h with rfl|rfl <;> simp [s.hx,s.hy]
  have b : 0 < q := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,zero_mul] at eq; omega
  unfold Street at g; dsimp only at g
  have ji : j ≤ i := by rcases g with ⟨x,_,_,e,f⟩|⟨x,_,_,e,f⟩ <;> omega
  refine ⟨useAll _,⟨fun _ l h => lane_level a eq l h _ _ _,
    fun _ l h r => lane_bal a eq l h _ _ _ r ji⟩,?_,?_⟩
  · intro t
    rw [lane_in a b]
    unfold single col
    rcases g with ⟨x,_,_,e,f⟩|⟨x,_,_,e,f⟩ <;> split_ifs <;> omega
  intro t
  rw [lane_out a b eq]
  unfold single col
  rcases g with ⟨x,_,_,e,f⟩|⟨x,_,_,e,f⟩ <;> split_ifs <;> omega

/-- A set of parallel lanes at one column, with phase length w. -/
def strip (s : Spec) (u w c d m : ℕ) :=
  bunch (lane d (10*c+5) (10*c+1) u (s.time d) (w/s.time d)) m

variable {w c m : ℕ}

structure Tiled (s : Spec) (d w : ℕ) : Prop where
  size : s.size d
  pos : 0 < w
  times : s.time d ∣ w

namespace Tiled

theorem endeq (h : Tiled s d w) (u : ℕ) : u + w / s.time d * s.time d = u+w := by
  rw [Nat.div_mul_cancel h.times]

theorem tick (h : Tiled s d w) : 0 < s.time d := by
  rcases h.size with rfl|rfl <;> simp [s.hx,s.hy]

theorem many (h : Tiled s d w) : 0 < w/s.time d :=
  Nat.div_pos (Nat.le_of_dvd h.pos h.times) h.tick

theorem street (h : Tiled s d w) (a : 1 ≤ c) (b : c ≤ n+1) :
    Block s n (strip s u w c d m) u (u+w) := by
  have lt := Nat.lt_add_of_pos_right (n:=u) h.pos
  apply stack_block lt
  intro _
  exact lane_block h.size (h.endeq u) lt (Or.inl ⟨c,a,b,rfl,rfl⟩)

theorem choose (h : Tiled s d w) (a : 1 ≤ c) (u : ℕ) {j : ℕ} (g : j ≤ m) :
    Route (strip s u w c d m) (d*j) u (u+w) (single c (d*j)) (single c (d*j)) := by
  have l := lane_route (n:=c) h.size (h.endeq u) (Nat.lt_add_of_pos_right h.pos)
    (i:=10*c+5) (j:=10*c+1) (Or.inl ⟨c,a,by omega,rfl,rfl⟩)
  rw [show (10*c+5)/10=c by omega,show (10*c+1)/10=c by omega] at l
  exact bunch_route g l

theorem amount (h : Tiled s d w) (a : 1 ≤ c) (u : ℕ) {x : ℕ} (g : x ≤ d*m)
    (dv : d ∣ x) : Route (strip s u w c d m) x u (u+w) (single c x) (single c x) := by
  obtain ⟨j,rfl⟩ := dv
  exact h.choose a u (Nat.le_of_mul_le_mul_left g (s.pos h.size))

end Tiled

theorem strip_count (s : Spec) (u w c d m : ℕ) :
    (strip s u w c d m).count = m*(w / s.time d) := by
  rw [strip,bunch,stack_count]
  simp [Net.count,lane]; exact Or.inl (Fintype.card_fin _)

theorem strip_straight (s : Spec) (u w c d m r t : ℕ) : offer (strip s u w c d m) r t = 0 := by
  unfold offer landed
  apply eval_zero
  intro i
  apply if_neg
  change ¬ (_ ∧ 10*c+1=10*r+3)
  omega

end Twin.Calendar
