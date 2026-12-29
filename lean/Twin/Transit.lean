import Twin.Debit

namespace Twin.Calendar
open Net
variable (s : Spec) (n r u w : ℕ)

def plain := slab s u w (n:=n) (fun _ => s.a) (fun _ => s.m)

def moving := (plain s n u s.x).plus (shuttle s r u)
def holding := (plain s n u (holdLen s)).plus (strip s u (holdLen s) r s.a 1)
def transfer := (moving s n r u).plus (holding s n r (u+s.x))

variable {s n r u w}

theorem plain_block (h : Tiled s s.a w) : Block s n (plain s n u w) u (u+w) :=
  slab_block h.pos (fun _ => h) _

theorem moving_block (a : 1 ≤ r) (b : r ≤ n) :
    Block s n (moving s n r u) u (u+s.x) :=
  parallel_block (plain_block (move_tile s)) (shuttle_block a b _ _)

theorem holding_block (a : 1 ≤ r) (b : r ≤ n) :
    Block s n (holding s n r u) u (u+holdLen s) :=
  parallel_block (plain_block (hold_tile s)) ((hold_tile s).street a (by omega))

theorem transfer_block (a : 1 ≤ r) (b : r ≤ n) :
    Block s n (transfer s n r u) u (u+segment s) := by
  rw [← split_len,← add_assoc]
  exact (moving_block a b).join (holding_block a b)

theorem transfer_offer (s : Spec) (n r u c t : ℕ) :
    offer (transfer s n r u) c t = if t=u+s.x ∧ c=r then s.a else 0 := by
  simp [transfer,moving,holding,plain,slab_straight,shuttle_offer,strip_straight]

variable (s) (M S : Finset (Fin n)) (r u)

theorem plain_route (h : Tiled s s.a w) :
    Route (plain s n u w) (∑ i, balance s M S r i) u (u+w)
      (Row.pre (balance s M S r)) (Row.pre (balance s M S r)) :=
  slab_route (fun _ => h) _ (fun i => (small_balance s M S r i).1)
    (fun i => (small_balance s M S r i).2)

theorem moving_route (ok : (S ∩ M).card ≤ 1) :
    Route (moving s n (r+1) u) (S.card*s.L) u (u+s.x)
      (bill s M S (r+1)) (bill s M S r) := by
  have a := (plain_route s (r+1) u M S (move_tile _)).parallel
    (shuttle_route (r:=r+1) (by omega) u (small_credit s M S (r+1) ok))
  rw [total,after_move] at a
  exact a

theorem holding_route (ok : (S ∩ M).card ≤ 1) :
    Route (holding s n (r+1) u) (S.card*s.L) u (u+holdLen s)
      (bill s M S r) (bill s M S r) := by
  have g : credit s M S r ≤ s.a*1 ∧ s.a ∣ credit s M S r := by
    rcases small_credit s M S r ok with h|h <;> simp [h]
  have a := (plain_route s r u M S (hold_tile _)).parallel
    ((hold_tile s).amount (c:=r+1) (by omega) u g.1 g.2)
  rw [total] at a
  exact a

theorem transfer_route (ok : (S ∩ M).card ≤ 1) (hr : r+1 ≤ n) :
    Route (transfer s n (r+1) u) (S.card*s.L) u (u+segment s)
      (bill s M S (r+1)) (bill s M S r) := by
  rw [← split_len,← add_assoc]
  exact Route.join (moving_block (by omega) hr) (holding_block (by omega) hr)
    (moving_route _ _ _ _ _ ok) (holding_route _ _ _ _ _ ok) le_rfl

end Twin.Calendar
