import Twin.PledgeUniform
import Twin.FixedFit

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay Capsule.CNF

def fixedPath (s : Spec) (F : File) :=
  F.full s ∧ F.m=F.n*2 ∧ F.line.Word s ∧ ∃ q d,F.line.Fixed q F.C d ∧ F.Z≤F.line.value s q

def rooms (s : Spec) := language (fixedPath s)

theorem compatible {F : File} {s : Spec} (g : fixedPath s F) : F.Path s := by
  obtain ⟨a,l,w,q,d,h,c⟩ := g
  exact ⟨a,l,w,q,h.fits,c⟩

theorem rooms_iff {v} (s : Spec) (g : Source v) :
    (∃ x,CNF.sat g x) ↔ rooms s (pathFile s g).code := by
  have eq := (Relay.result s g).path
  unfold rooms flow at *
  rw [language_code] at eq ⊢
  constructor
  · intro r
    obtain ⟨a,l,w,_⟩ := eq.mp r
    obtain ⟨y,z⟩ := (CNF.original g).mp r
    obtain ⟨p,d,f,h⟩ := Capsule.attain s z
    rw [zero_mul,add_zero] at f
    let A := circuit s (CNF.build g)
    have m := listed (A.out 0).N.num A.path (capacity s (2*mass g)) (target s (CNF.build g))
    have e : executes A.valid (capacity s (2*mass g)) p d := h
    exact ⟨a,l,w,_,_,(stable (Pledge.move m e)).2,((equal_value m s p).trans f).ge⟩
  exact fun h => eq.mpr (compatible h)

variable {F : File} {s : Spec}

def selected {n : ℕ} (w : ℕ → ℕ) (i : Fin n) := decide (0<w i.val)
def base {n : ℕ} (w : ℕ → ℕ) (i : Fin n) := w i.val-1

def typed (F : File) (q : Fin F.n → Bool) (d : Fin F.n → ℕ) (k : ℕ) :=
  if h : k<F.n then if q ⟨k,h⟩ then d ⟨k,h⟩+1 else 0 else 0

theorem present_bound {q d} (h : F.line.Fixed q F.C d) :
    ∀ i,typed F q d i≤F.C+1 := by
  intro i
  unfold typed
  split
  next g =>
    split
    next p => exact Nat.succ_le_succ ((Nat.le_add_right _ _).trans (h.1 ⟨i,g⟩ p).2)
    omega
  omega

end
end Twin.Pledge

