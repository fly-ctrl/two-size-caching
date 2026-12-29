import Twin.DirectSound

namespace Twin.Direct
open Finset

namespace Layout
open Clock
variable {n : ℕ} (G : Graph n) (k : ℕ)

variable (S : Finset (Fin n))

def tag (i : Fin n) : Equiv.Perm (Slot k) :=
  if i∈S then Equiv.refl _ else Equiv.swap (head k) (tail k)

def keep : Id G k → Bool
  | .inl (i,j) => decide (i∈S ∨ j≠head k)
  | .inr _ => false

def freePin (i : Fin n) (b) := if i∈S then absent k b else head k

def color : Id G k → Slot k
  | .inl (i,j) => tag k S i j
  | .inr (e,b) => tag k S (y G e) (freePin k S (y G e) b)

theorem assigned (f : G.Free S) (e : Arc G) (b : Bool) (j : Slot k)
    (a : x G e ∈ S ∨ j ≠ head k) (m : j≠absent k false) :
    tag k S (x G e) j ≠ tag k S (y G e) (freePin k S (y G e) b) := by
  have l := edge G e
  have r : j≠tail k := m
  by_cases w : x G e∈S
  · have z : y G e∉S := f _ _ l.1 l.2 w
    simpa [tag,w,z,freePin] using r
  have n := a.resolve_left w
  cases b <;> by_cases z : y G e∈S <;>
    simp [tag,w,z,freePin,absent,Equiv.swap_apply_of_ne_of_ne n r,n,r]

end Layout

end Twin.Direct
