import Twin.CapsulePay

namespace Twin.Capsule
open Finset Row

def wide (n : ℕ) : Row n := fun _ => 2

def plain (s : Spec) (n : ℕ) (c z : Bool) := Plain.slab s c z (wide n)

def full (s : Spec) (C : ℕ) {n : ℕ} (V : Row n) := Plain.state s false C (wide n) V

namespace full
variable {s : Spec} {C n : ℕ} {V : Row n}

theorem high (b : full s C V) (i) : V i≤2*s.L := b.2.1 i
theorem dvd (b : full s C V) (i) : s.b ∣ V i := b.2.2 i
theorem all (b : full s C V) : pre V n=C := (pre_all V).trans b.1
theorem core (b : banded s C V) : full s C V := by
  refine ⟨b.1,fun i => ?_,fun i => ?_⟩
  · change V i≤2*s.L
    have := b.2 i
    omega
  have v : s.b∣s.L := Nat.dvd_lcm_right _ _
  rcases b.2 i with e|e
  · rw [e];exact v
  rw [e];exact dvd_mul_of_dvd_right v _
end full

def flush (s : Spec) (n : ℕ) (z : Bool) :=
  (plain s n true z).seq (plain s n false false)

def wash (s : Spec) (n : ℕ) (z : Bool) : ℕ → Block s n
  | 0 => flush s n z
  | d+1 => (wash s n z d).seq (flush s n false)

variable {s : Spec} {n C : ℕ} {z : Bool} {V U W : Row n} {d : ℕ}
theorem spread (g : banded s C U) (h : advance z V U) (c : Bool) :
    (plain s n c z).Plan C V U 0 :=
  Plain.plan (full.core g).2.1 g h c

theorem wash_plan (g : banded s C U) (h : advance z V U) (d) :
    (wash s n z d).Plan C V U 0 := by
  induction d with
  | zero => exact (spread g h true).seq (spread g (.refl _) false)
  | succ d ih => exact ih.seq ((spread g (.refl _) true).seq (spread g (.refl _) false))

def paths (n : ℕ) (z : Bool) (r : ℕ) := z=false ∨ r≤n-3

theorem flush_read (g : (flush s n z).Run C V U) :
    full s C U ∧ ∀ r, paths n z r → ∃ A, s.a∣A ∧ pre U r≤A ∧ A≤pre V r := by
  obtain ⟨W,h,l⟩ := g.split
  obtain ⟨x,r⟩ := Plain.read h
  obtain ⟨y,b⟩ := Plain.read l
  exact ⟨y,fun i a => ⟨pre W i,pre_dvd x.2.2 i,b i (.inl rfl),r i a⟩⟩

theorem wash_read (g : (wash s n z d).Run C V U) :
    full s C U ∧ ∀ r, paths n z r → pre U r ≤ pre V r := by
  induction d generalizing U with
  | zero =>
    obtain ⟨a,b⟩ := flush_read g
    refine ⟨a,?_⟩
    intro r h
    obtain ⟨_,_,l,u⟩ := b r h
    exact l.trans u
  | succ d ih =>
    rw [wash] at g
    obtain ⟨W,l,m⟩ := g.split
    obtain ⟨a,b⟩ := flush_read m
    refine ⟨a,?_⟩
    intro r h
    obtain ⟨_,_,y,w⟩ := b r (.inl rfl)
    exact y.trans (w.trans ((ih l).2 r h))

end Twin.Capsule

