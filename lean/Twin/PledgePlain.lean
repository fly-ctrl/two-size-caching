import Twin.PledgePlan

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {n C u v k l : ℕ} {V W U : Row n} {A B : Block s n}

def layer (s : Spec) (c z : Bool) (W U : Row n) : Plan (Plain.slab s c z W) := fun t =>
  let B := Plain.set s c z W t
  ⟨Copy.get B U,Copy.location B U U⟩

variable {c z : Bool}
open Plain

theorem prepare (w : ∀ i, U i≤W i*s.L) (b : banded s C U) (g : Capsule.advance z V U) (c : Bool) :
    Good (layer s c z W U) C V U 0 := by
  intro t
  let B := set s c z W t
  have h : Copy.Supply B U := by
    have a : each s c ∣ s.L := ⟨pieces s c,(each_pieces s c).symm⟩
    have e : each s c≤s.L := Nat.le_of_dvd s.L_pos a
    refine ⟨fun _ => s.pos (each_size s c),?_,?_,?_⟩
    · intro i
      rcases b.2 i with r|r
      · rw [r];exact a
      rw [r];exact dvd_mul_of_dvd_right a _
    · intro i
      change _≤ each s c * (W i * pieces s c)
      rw [mul_left_comm,each_pieces]
      exact w i
    intro i
    change each s c ≤ _
    have := b.2 i
    omega
  have v (i) : s.size (B.task i).d := each_size _ _
  refine ⟨⟨h.seated (fun _ => le_rfl) b v,?_,?_⟩,?_⟩
  · intro i _ _
    have y := (h.range U i).2
    rw [← pre_step] at y
    exact y.trans (g _)
  · intro i _ _
    exact (h.range U i).1
  · have e := h.pay v
    change _ = ∑ i, s.time (each s c)*U i at e
    rw [← Finset.mul_sum,b.1] at e
    rw [zero_mul,add_zero]
    exact e


def purge (s : Spec) (z : Bool) (U : Row n) : Plan (flush s n z) :=
  seq (layer s true z (wide n) U) (layer s false false (wide n) U)

def clear (s : Spec) (z : Bool) (U : Row n) : ∀ d, Plan (wash s n z d)
  | 0 => purge s z U
  | d+1 => seq (clear s z U d) (purge s false U)

theorem spread (h : banded s C U) (g : Capsule.advance z V U) (c : Bool) :
    Good (layer s c z (wide n) U) C V U 0 := prepare (full.core h).2.1 h g c

theorem complete (h : banded s C U) (g : Capsule.advance z V U) (d) :
    Good (clear s z U d) C V U 0 := by
  induction d with
  | zero => exact (spread h g true).join (spread h (.refl _) false)
  | succ d ih => exact ih.join ((spread h (.refl _) true).join (spread h (.refl _) false))

end
end Twin.Pledge
