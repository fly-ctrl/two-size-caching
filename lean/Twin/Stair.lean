import Twin.Transit

namespace Twin.Calendar
open Net
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (z : ℕ)

def doneAt (s : Spec) (z q : ℕ) := z + testLen s + q*segment s

@[simp] theorem done_zero : doneAt s z 0 = z+testLen s := by simp [doneAt]
theorem done_next (q : ℕ) : doneAt s z (q+1) = doneAt s z q + segment s := by
  unfold doneAt; ring
theorem done_pos (q : ℕ) : z+s.y+s.y < doneAt s z q := by
  have := test_len s
  unfold doneAt; omega

def stair : ℕ → Net
  | 0 => debit s M z
  | q+1 => (stair q).plus (transfer s n (n-q) (doneAt s z q))

variable {q : ℕ}

theorem stair_block (b : q ≤ n) : Block s n (stair s M z q) z (doneAt s z q) := by
  induction q with
  | zero => rw [stair,done_zero]; exact debit_block _ _ _
  | succ q ih =>
    rw [stair,done_next]
    exact (ih (by omega)).join (transfer_block (by omega) (by omega))

theorem stair_route (S : Finset (Fin n)) (ok : (S ∩ M).card ≤ 1) (b : q ≤ n) :
    Route (stair s M z q) (S.card*s.L) z (doneAt s z q)
      (Row.pre (Row.mark s S)) (bill s M S (n-q)) := by
  induction q with
  | zero =>
    rw [stair,done_zero,Nat.sub_zero]
    exact debit_route _ _ _ _ ok
  | succ q ih =>
    rw [stair,done_next]
    have a : n-q=n-(q+1)+1 := by omega
    rw [a]
    have t := ih (by omega)
    rw [a] at t
    exact Route.join (stair_block _ _ _ (by omega)) (transfer_block (by omega) (by omega))
      t (transfer_route _ _ _ _ _ ok (by omega)) le_rfl

theorem stair_read (b : q ≤ n) (p : (stair s M z q).Pick) (C : ℕ)
    (a : (stair s M z q).level p z=C) :
    ∃ Z, Sample s C M Z ∧ ∀ i : Fin n, sums Z i = front (stair s M z q) p (i.val+1) z := by
  induction q with
  | zero => exact debit_read s M z p C a
  | succ q ih =>
    rw [stair] at p
    have h := (transfer_block (s:=s) (u:=doneAt s z q) (r:=n-q) (n:=n)
      (by omega) (by omega)).good
    have g : z < doneAt s z q := by have := done_pos s z q; omega
    erw [level_plus,h.off _ _ (.inl g),add_zero] at a
    obtain ⟨Z,w,f⟩ := ih (by omega) _ a
    refine ⟨Z,w,fun i => ?_⟩
    erw [front_plus,no_front h _ _ (.inl g),add_zero]
    exact f i

theorem stair_events (b : q ≤ n) (r t : ℕ)
    (h : 0 < offer (stair s M z q) r t) :
    n-q < r ∧ r ≤ n ∧ t = doneAt s z (n-r) + s.x ∧
    t+holdLen s ≤ doneAt s z q ∧ offer (stair s M z q) r t = s.a := by
  induction q with
  | zero =>
    rw [stair,debit_offer] at h
    contradiction
  | succ q ih =>
    rw [stair,offer_plus,transfer_offer] at h ⊢
    rw [done_next]
    have eq := split_len s
    split_ifs at h ⊢
    · next e =>
        have d : n-r=q := by omega
        rw [d]
        have y : offer (stair s M z q) r t = 0 := by
          by_contra! j
          have := ih (by omega) (by omega)
          omega
        omega
    · have := ih (by omega) (by omega)
      omega

def hops {n} (M : Finset (Fin n)) := if M=∅ then 0 else n
theorem hops_le {n} (M : Finset (Fin n)) : hops M ≤ n := by unfold hops; split <;> omega

theorem return_route (S : Finset (Fin n)) (ok : (S ∩ M).card ≤ 1) :
    Route (stair s M z (hops M)) (S.card*s.L) z (doneAt s z (hops M))
      (Row.pre (Row.mark s S)) (Row.pre (Row.mark s S)) := by
  have e : bill s M S (n-hops M) = Row.pre (Row.mark s S) := by
    by_cases h : M = ∅
    · funext r; simp [bill,h,single,credit,balance,discount,Row.pre]
    simp [hops,h]
  have t := stair_route s M z S ok (hops_le M)
  rw [e] at t
  exact t

end Twin.Calendar
