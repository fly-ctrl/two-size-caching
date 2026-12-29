import Twin.PaperTrack

namespace Twin.Calendar
open Net
variable {n r u w : ℕ} {s : Spec} {M : Finset (Fin n)}

def restP (s : Spec) (n u : ℕ) : (rest s n u).Pick :=
  first s u (pause s) (n:=n) (fun _ => s.b) (fun _ => s.h)

def plainP (s : Spec) (n u w : ℕ) : (plain s n u w).Pick :=
  first s u w (n:=n) (fun _ => s.a) (fun _ => s.m)

def transferP (s : Spec) (n r u : ℕ) : (transfer s n r u).Pick :=
  Sum.elim (Sum.elim (plainP s n u s.x) (fun _ => false))
    (Sum.elim (plainP s n (u+s.x) (holdLen s)) (fun _ => false))

def debitP (s : Spec) (M : Finset (Fin n)) (z : ℕ) : (debit s M z).Pick :=
  Sum.elim (first s z (testLen s) (testSize s M) (testMult s M)) (fun _ => false)

def stairP (s : Spec) (M : Finset (Fin n)) (z : ℕ) :
    (q : ℕ) → (stair s M z q).Pick
  | 0 => debitP s M z
  | q+1 => Sum.elim (stairP s M z q) (transferP s n (n-q) (doneAt s z q))

def seriesP (s : Spec) (u : ℕ) : (A : Tests n) → (build s u A).Pick
  | [] => restP s n u
  | M::A => Sum.elim (Sum.elim (restP s n u) (stairP s M (u+pause s) (hops M)))
      (seriesP s (nextDate s u M) A)

def baseP (s : Spec) (A : Tests n) : (base s A).Pick :=
  Sum.elim (Sum.elim (restP s n 0) (seriesP s (start s) A)) (restP s n (finish s A))

def mask (s : Spec) (A : Tests n) : (net s A).Pick :=
  Sum.elim (baseP s A) (fun _ => false)

theorem restD : Display (rest s n u) (restP s n u) n u (u+pause s) :=
  slab_display (fun _ => pause_tile s) (fun _ => s.h_pos)

theorem plainD (a : Tiled s s.a w) :
    Display (plain s n u w) (plainP s n u w) n u (u+w) :=
  slab_display (fun _ => a) (fun _ => s.m_pos)

theorem transferD (l : 1 ≤ r) (h : r ≤ n) :
    Display (transfer s n r u) (transferP s n r u) n u (u+segment s) := by
  rw [← split_len,← add_assoc]
  exact ((plainD (move_tile s)).ignore (shuttle s r u)).join
    ((plainD (hold_tile s)).ignore _) (moving_block l h) (holding_block l h)

theorem debitD : Display (debit s M u) (debitP s M u) n u (u+testLen s) := by
  have a (i : Fin n) : 0 < testMult s M i := by
    unfold testMult;have := s.h_pos;have := s.m_two; split_ifs <;> omega
  exact (slab_display (u:=u) (test_tiles s M) a).ignore _

theorem stairD (h : r ≤ n) :
    Display (stair s M u r) (stairP s M u r) n u (doneAt s u r) := by
  induction r with
  | zero => rw [done_zero];exact debitD
  | succ r ih =>
    rw [done_next]
    have a : 1 ≤ n-r := by omega
    exact (ih (by omega)).join (transferD a (by omega))
      (stair_block s M u (by omega)) (transfer_block a (by omega))

theorem seriesD (s : Spec) (A : Tests n) (u : ℕ) :
    Display (build s u A) (seriesP s u A) n u (dates s u A) := by
  induction A generalizing u with
  | nil => exact restD
  | cons m A ih =>
    have a := restD (s:=s) (n:=n) (u:=u)
    have b := a.join (stairD (hops_le m)) (rest_block s u)
      (stair_block s m (u+pause s) (hops_le m))
    exact b.join (ih (nextDate s u m)) (cycle_block _ _ _) (schedule _ _ _)

theorem allD (s : Spec) (A : Tests n) :
    Display (net s A) (mask s A) n 0 (length s A) := by
  have x := restD (n:=n) (s:=s) (u:=0)
  rw [zero_add] at x
  have b := x.join (seriesD s A (start s)) (initial s) (middle s A)
  have y := b.join restD ((initial s).join (middle s A)) (rest_block s (finish s A))
  exact y.ignore _

end Twin.Calendar
