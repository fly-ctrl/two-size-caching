import Twin.CapsulePlain

namespace Twin.Capsule
open Finset Row

variable {n : ℕ} {s : Spec} {c z : Bool} {W V U : Row n} {C : ℕ}

def advance (z : Bool) (V U : Row n) := ∀ i : Fin n, pre U (i.val+1) ≤ pre V (move z i)

theorem advance.refl (V : Row n) : advance false V V := fun _ => le_rfl

namespace Plain
theorem plan (w : ∀ i, U i≤W i*s.L) (b : banded s C U) (g : advance z V U) (c : Bool) :
    (slab s c z W).Plan C V U 0 := by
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
  refine ⟨Copy.get B U,Copy.location B U U,⟨h.seated (fun _ => le_rfl) b v,?_,?_⟩,?_⟩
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

theorem pinned (h : state s c C W V) (m : (∑ i,W i*s.L)=C) :
    V=fun i => W i*s.L := by
  funext i
  exact (sum_eq_sum_iff_of_le (s:=univ) (fun v _ => h.2.1 v)).mp (h.1.trans m.symm)
    i (mem_univ i)

theorem runs_first {t} {p : ((slab s c z W).out t).N.Pick}
    (g : ((slab s c z W).out t).N.Packed p C t (t+(slab s c z W).duration)) :
    ∃ U, (slab s c z W).Run C (fun i => W i*s.L) U := by
  simp only [slab,Copy.group] at p g
  refine ⟨_,t,p,g,?_,stops _ _ _ _ _ p⟩
  intro r
  simp only [slab,Copy.group]
  rw [Bundle.starts,pre]
  apply sum_le_sum
  intro i _
  have a : i.val+1≤((set s c z W t).task i).i := by
    change i.val+1≤move z i
    unfold move
    split <;> omega
  have e := upper s c z W t p i
  split_ifs <;> omega
end Plain

end Twin.Capsule
