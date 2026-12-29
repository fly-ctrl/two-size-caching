import Twin.Slab

namespace Twin.Calendar
open Net Finset

def W (s : Spec) := Nat.lcm s.x s.y
def testLen (s : Spec) := 3*W s
def holdLen (s : Spec) := 2*W s - s.x
def segment (s : Spec) := 2*W s
def pause (s : Spec) := 4*s.y

variable (s : Spec)

theorem Wx : s.x ≤ W s := Nat.le_of_dvd (Nat.lcm_pos s.hx s.hy) (Nat.dvd_lcm_left _ _)
theorem Wy : s.y ≤ W s := Nat.le_of_dvd (Nat.lcm_pos s.hx s.hy) (Nat.dvd_lcm_right _ _)
theorem pause_len : s.y+s.y+s.y < pause s := by have := s.hy; unfold pause; omega
theorem test_len : s.y+s.y < testLen s := by have := Wy s; have := s.hy; unfold testLen; omega
theorem hold_len : s.y ≤ holdLen s := by have := Wy s; have := Wx s; unfold holdLen; omega
theorem split_len : s.x + holdLen s = segment s := by
  unfold holdLen segment; have := Wx s; omega

theorem pause_tile : Tiled s s.b (pause s) :=
  ⟨Or.inr rfl,by have := pause_len s; omega,by simp [pause]⟩

theorem test_tile {d} (h : s.size d) : Tiled s d (testLen s) := by
  refine ⟨h,by have := test_len s;omega,?_⟩
  apply dvd_mul_of_dvd_right
  rcases h with rfl | rfl
  · rw [s.time_a]; exact Nat.dvd_lcm_left _ _
  rw [s.time_b]; exact Nat.dvd_lcm_right _ _

theorem hold_tile : Tiled s s.a (holdLen s) :=
  ⟨Or.inl rfl,s.hy.trans_le (hold_len s),by
    rw [s.time_a]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _) (dvd_refl _)⟩

theorem move_tile : Tiled s s.a s.x := ⟨Or.inl rfl,s.hx,by simp⟩

/-- One real a-job, leaving r+1 and arriving at r. -/
def shuttle (r u : ℕ) := lane s.a (10*(r+1)+4) (10*r+3) u s.x 1

variable {n r u : ℕ} {s}

theorem shuttle_block (l : 1 ≤ r) (h : r ≤ n) (s : Spec) (u : ℕ) :
    Block s n (shuttle s r u) u (u+s.x) := by
  simpa only [s.time_a,shuttle] using lane_block (s:=s) (q:=1) (d:=s.a)
    (i:=10*(r+1)+4) (j:=10*r+3) (.inl rfl) (u:=u) (v:=u+s.x) (by simp)
    (Nat.lt_add_of_pos_right s.hx) (n:=n) (.inr ⟨r,l,h,rfl,rfl⟩)

theorem shuttle_route (l : 1 ≤ r) (u : ℕ) {x : ℕ} (z : x=0 ∨ x=s.a) :
    Route (shuttle s r u) x u (u+s.x) (single (r+1) x) (single r x) := by
  rcases z with rfl|rfl
  · have e (i : ℕ) : single i 0 = fun _ => 0 := by funext t; simp [single]
    rw [e,e]; exact route_empty _ _ _
  have b := lane_route (s:=s) (q:=1) (d:=s.a) (i:=10*(r+1)+4) (j:=10*r+3)
    (.inl rfl) (u:=u) (v:=u+s.x) (by simp) (Nat.lt_add_of_pos_right s.hx) (n:=r)
    (.inr ⟨r,l,le_rfl,rfl,rfl⟩)
  rw [show (10*(r+1)+4)/10=r+1 by omega,show (10*r+3)/10=r by omega,s.time_a] at b
  exact b

theorem shuttle_offer (s : Spec) (r u c t : ℕ) :
    offer (shuttle s r u) c t = if t=u+s.x ∧ c=r then s.a else 0 := by
  change (∑ i : Fin 1, if u+(i.val+1)*s.x=t ∧ 10*r+3=10*c+3 then s.a else 0) = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,zero_add,one_mul]
  split_ifs <;> omega

theorem shuttle_count (s : Spec) (r u : ℕ) : (shuttle s r u).count = 1 := Fintype.card_fin _

end Twin.Calendar
