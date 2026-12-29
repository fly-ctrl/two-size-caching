import Twin.SeamReceipt

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Capsule.CNF

/-- A single finite parameter, independent of the Boolean input. -/
def Kit (s : Spec) :=
  {w : Gap.Pair × ℕ × ℕ × ℕ //
    Gap.Contrast s (Gap.least s) w.1 w.2.1 ∧ Tier s w.2.2.1 w.2.2.2}

theorem available (s : Spec) : Nonempty (Kit s) := by
  obtain ⟨A,T,a⟩ := Gap.realize (Gap.minimum s).2 (Gap.minimum s).1
  obtain ⟨i,j,b⟩ := tiers s
  exact ⟨⟨(A,T,i,j),a,b⟩⟩

namespace Kit
variable {s : Spec} (k : Kit s)

abbrev A := k.val.1
abbrev T := k.val.2.1
abbrev i := k.val.2.2.1
abbrev j := k.val.2.2.2
theorem profile : Gap.Contrast s (Gap.least s) k.A k.T := k.property.1
theorem early : Tier s k.i k.j := k.property.2

abbrev n := k.A.work.count

def demand (r : ℕ) := 3*(2*r)+4

abbrev south := smallJobs s k.A k.T (left k.n*s.m)
abbrev north (r : ℕ) := bigJobs s k.A k.T (right k.n (demand r)*s.h)
abbrev net (r : ℕ) := deck (scheme k.A.work s k.i k.j k.south (k.north r)) s k.T
def red (r : ℕ) : (k.net r).Pick :=
  keep s k.T (selectAll k.A.red s k.i k.j k.south (k.north r))
def blue (r : ℕ) : (k.net r).Pick :=
  keep s k.T (selectAll k.A.blue s k.i k.j k.south (k.north r))

def origin (r : ℕ) := (k.net r).splitLine 3
def countLimit (r : ℕ) := k.n+k.T*capacity s (2*r)+k.T*s.h

theorem core (r : ℕ) (h : 4*k.n+5≤demand r) :
    Dock s (k.origin r) (capacity s (2*r)) (row (k.net r) k.T) (k.red r) (k.blue r) ∧
    (k.net r).count≤k.countLimit r := by
  obtain ⟨w,g⟩ := lengths s k.n (demand r) h
  exact constructed k.profile w k.early g

variable {v : ℕ} (G : Source v)

abbrev size := mass (Key.pad G k.n)
abbrev formula := Key.homogeneous (Key.pad G k.n)
abbrev line := wire (k.origin (k.size G)) (row (k.net (k.size G)) k.T) s (k.formula G)
abbrev cap := capacity s (2*k.size G)
abbrev value := optimum (k.origin (k.size G)) s (k.red (k.size G)) (k.formula G)

def shares : (k.net (k.size G)).Id ⊕ (unitNet s (k.formula G)).Id → ℕ :=
  Sum.elim (fun i => if k.red (k.size G) i then (k.origin (k.size G)).size i else 0)
    (startAmounts s (k.formula G) 0)

theorem enough : 4*k.n+5≤demand (k.size G) := by
  rw [size,Key.size,demand]
  unfold mass
  omega

theorem result :
    Outcome (∃ x,sat G x) s (k.line G) (k.cap G) (k.value G) (fun i => (k.shares G i:ℝ)) := by
  have a := (k.core _ (k.enough G)).1.result (Key.frontier _) (Key.easy _) (Key.lock G k.n)
  have b : (fun i => (k.shares G i:ℝ)) =
      Sum.elim ((k.origin (k.size G)).units (k.red (k.size G))) (vector s (k.formula G)) := by
    funext i
    cases i with
    | inl i => simp only [shares,Sum.elim_inl,Line.units,Nat.cast_ite,Nat.cast_zero]
    | inr i => rfl
  rw [b]
  exact a
end Kit

end
end Twin.Seam
