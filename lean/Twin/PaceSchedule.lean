import Twin.PaceInstruction

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable (A : Scheme)
def square := A.lanes * A.lanes
def period := A.lanes + (square A + square A)
def bank (t i : ℕ) := i + A.lanes*(t%2)
def start (t : ℕ) := period A*t
def first (t : ℕ) := start A t + A.lanes
def time (n : ℕ) := n/period A
def phase (n : ℕ) := n%period A
def offset (n : ℕ) := phase A n-A.lanes
def earlier (n : ℕ) := square A ≤ offset A n
instance (n : ℕ) : Decidable (earlier A n) := by unfold earlier; infer_instance
def pair (n : ℕ) := if earlier A n then offset A n-square A else offset A n
def row (n : ℕ) := pair A n/A.lanes
def col (n : ℕ) := pair A n%A.lanes
def reading (n : ℕ) := if earlier A n then time A n-1 else time A n

def address (n : ℕ) :=
  bank A (time A n) (if phase A n<A.lanes then phase A n else col A n)
def lookup (n : ℕ) := if phase A n<A.lanes then address A n else bank A (reading A n) (row A n)

def gate (n a b z : ℕ) :=
  (phase A n<A.lanes → z<A.labels ∧ A.localTest (time A n) (phase A n) z) ∧
  (A.lanes≤phase A n → z=a ∧
    (¬earlier A n → row A n≠col A n → A.across (time A n) (row A n) b (col A n) a) ∧
    (earlier A n → time A n≠0 → A.step (time A n-1) (row A n) b (col A n) a))

def machine : Device where
  words := 2*A.lanes
  limit := A.labels+1
  turns := start A (A.steps+1)
  addr n _ := address A n
  peer n _ := lookup A n
  test n _ a b _ z := gate A n a b z

theorem begins (t : ℕ) : start A (t+1)=start A t+period A := Nat.mul_succ _ _
theorem span (t : ℕ) : first A t≤start A (t+1) := by
  rw [begins,first,period]
  omega
theorem pos (e : 0<A.lanes) : 0<period A := by unfold period;omega
theorem running (l : 0 < A.lanes) : 0 < (machine A).turns := Nat.mul_pos (pos _ l) (Nat.succ_pos _)
theorem bank_lt (t : ℕ) {i : ℕ} (h : i<A.lanes) :
    bank A t i < (machine A).words := by
  rw [machine]
  change i+A.lanes*(t%2) < 2*A.lanes
  rw [Nat.mul_comm 2]
  exact push_lt h (Nat.mod_lt _ (by decide))

theorem bank_div (t : ℕ) {i : ℕ} (h : i<A.lanes) :
    bank A t i/A.lanes=t%2 := tail_push h _
theorem bank_inj (t : ℕ) {i j : ℕ} : bank A t i = bank A t j ↔ i=j :=
  Nat.add_right_cancel_iff
theorem distinct (t : ℕ) {i j : ℕ} (u : i<A.lanes) (v : j<A.lanes) :
    bank A t i ≠ bank A (t+1) j := by
  intro e
  have b := congrArg (fun n => n/A.lanes) e
  rw [bank_div _ _ u,bank_div _ _ v] at b
  omega
end Scan

end RAM

end
end Twin.Pace
