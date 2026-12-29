import Twin.Stair

namespace Twin.Calendar
open Net
variable {n : ℕ} (s : Spec) (u : ℕ) (M : Finset (Fin n))

def rest (s : Spec) (n u : ℕ) :=
  slab s u (pause s) (n:=n) (fun _ => s.b) (fun _ => s.h)

def cycle := (rest s n u).plus (stair s M (u+pause s) (hops M))
def nextDate := doneAt s (u+pause s) (hops M)
def dates (s : Spec) (u : ℕ) : Tests n → ℕ
  | [] => u+pause s
  | m::A => dates s (nextDate s u m) A

def build (s : Spec) (u : ℕ) : Tests n → Net
  | [] => rest s n u
  | m::A => (cycle s u m).plus (build s (nextDate s u m) A)

theorem rest_block : Block s n (rest s n u) u (u+pause s) :=
  slab_block (pause_tile s).pos (fun _ => pause_tile s) _

theorem rest_offer (r t : ℕ) : offer (rest s n u) r t = 0 :=
  slab_straight _ _ _ _ _ _ _

theorem rest_div (p : (rest s n u).Pick) (r t : ℕ) :
    s.b ∣ front (rest s n u) p r t := by
  apply Finset.dvd_sum
  intro i _
  dsimp only
  split_ifs <;> first | exact dvd_refl _ | exact dvd_zero _

theorem rest_route (S : Finset (Fin n)) :
    Route (rest s n u) (S.card*s.L) u (u+pause s)
      (Row.pre (Row.mark s S)) (Row.pre (Row.mark s S)) := by
  have a := Row.mark_state (s:=s) (S:=S) rfl
  have q := slab_route (n:=n) (fun _ => pause_tile s) u (M:=fun _ => s.h)
    (V:=Row.mark s S) (by intro i;rw [s.b_mul_h];exact a.cap i) a.step
  rw [Row.mark_sum] at q
  exact q

theorem next_lt : u+pause s < nextDate s u M := by
  have := done_pos s (u+pause s) (hops M)
  unfold nextDate; omega

theorem cycle_block : Block s n (cycle s u M) u (nextDate s u M) :=
  (rest_block _ _).join (stair_block _ _ _ (hops_le M))

theorem cycle_route (S : Finset (Fin n)) (ok : (S ∩ M).card ≤ 1) :
    Route (cycle s u M) (S.card*s.L) u (nextDate s u M)
      (Row.pre (Row.mark s S)) (Row.pre (Row.mark s S)) :=
  Route.join (rest_block _ _) (stair_block _ _ _ (hops_le M))
    (rest_route _ _ _) (return_route _ _ _ _ ok) le_rfl

theorem cycle_events (r t : ℕ) (h : 0 < offer (cycle s u M) r t) :
    M ≠ ∅ ∧ t = doneAt s (u+pause s) (n-r) + s.x ∧
    t+holdLen s ≤ nextDate s u M ∧ offer (cycle s u M) r t = s.a := by
  rw [cycle,offer_plus,rest_offer,zero_add] at h ⊢
  obtain ⟨l,b,e,d,f⟩ := stair_events _ _ _ (hops_le M) r t h
  refine ⟨?_,e,d,f⟩
  intro z
  rw [hops,if_pos z] at l
  omega

variable (A : Tests n)

theorem dates_bound : u+pause s ≤ dates s u A := by
  induction A generalizing u with
  | nil => exact le_rfl
  | cons m A ih =>
    rw [dates]
    have := next_lt s u m
    specialize ih (nextDate s u m)
    omega

theorem schedule : Block s n (build s u A) u (dates s u A) := by
  induction A generalizing u with
  | nil => exact rest_block _ _
  | cons m A ih => exact (cycle_block _ _ _).join (ih _)

theorem initial_div (p : (build s u A).Pick) (r : ℕ) :
    s.b ∣ front (build s u A) p r (u+s.y) := by
  have := pause_len s
  cases A with
  | nil => exact rest_div _ _ _ _ _
  | cons m A =>
    have h := (schedule s (nextDate s u m) A).good
    have j := (stair_block s m (u+pause s) (hops_le m)).good
    have := next_lt s u m
    erw [front_plus,no_front h _ _ (.inl (by omega)),add_zero,
      front_plus,no_front j _ _ (.inl (by omega)),add_zero]
    exact rest_div _ _ _ _ _

theorem initial_none (r t : ℕ) (d : t ≤ u+s.y) :
    offer (build s u A) r t = 0 := by
  cases A with
  | nil => exact rest_offer _ _ _ _
  | cons m A =>
    have h := (schedule s (nextDate s u m) A).good
    have j := (stair_block s m (u+pause s) (hops_le m)).good
    have := pause_len s
    have := next_lt s u m
    rw [build,cycle,offer_plus,offer_plus,rest_offer,no_land h _ (.inl (by omega)),
      no_land j _ (.inl (by omega)),add_zero,add_zero]

end Twin.Calendar
