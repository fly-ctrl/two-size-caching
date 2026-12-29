import Twin.RaysReprice

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Switch
open Mix
variable {s : Spec} {n C : ℕ} {V W F : Row n} {M : Finset (Fin n)}
    {a b : Fin n} (z : Switch s M V W a b) (t : ℕ)

include z in
theorem plan (co : Nat.Coprime s.a s.b) (h : Debit s M V F 0)
    (c : banded s C V) (d : banded s C W) :
    Carry (Mix.block s M) C V W (change s) := by
  obtain ⟨r,k⟩ := h.used
  intro u
  refine ⟨play s M V W F u,whereNew s M V W F r u,
    ⟨z.homes u h c d k,?_,?_⟩,z.value u co h c d⟩
  · rintro ((i|i)|i) _ l
    · exact ((h.first c u).window (V:=V) (fun v => Nat.sub_le (V v) (F v)) i).2
    · exact ((interior s M u i.1).1.ne' l).elim
    exact (slot_inside s c r).2.trans (increasing _ (Nat.succ_le_succ r.isLt.le))
  rintro ((i|i)|i) _ l
  · change Mix.mid s M u i.1=u+(s.x+s.y) at l
    rw [← add_assoc] at l
    exact ((interior s M u i.1).2.ne l).elim
  · exact ((last_supply d M u).window (V:=W) (fun _ => le_rfl) i).1
  change u+s.x=u+(s.x+s.y) at l
  have := s.hy
  omega

theorem debit {i j : Fin n} (p : V i≠2*s.L ∨ V j≠2*s.L) :
    ∃ F, Debit s {i,j} V F 0 := by
  have g : ∃ k : Fin n,k∈({i,j} : Finset (Fin n)) ∧
      ∀ v,v∈({i,j} : Finset (Fin n)) → V v=2*s.L → v=k := by
    rcases p with h|h
    · refine ⟨j,by simp,?_⟩
      intro v e u
      simp only [mem_insert,mem_singleton] at e
      exact e.resolve_left (fun r => h (r ▸ u))
    refine ⟨i,by simp,?_⟩
    intro v e u
    simp only [mem_insert,mem_singleton] at e
    exact e.resolve_right (fun r => h (r ▸ u))
  obtain ⟨k,m,e⟩ := g
  let D : Row n := fun v => if v=k then s.a else 0
  refine ⟨D,?_,?_,?_,k,by simp [D]⟩
  · intro v
    by_cases w : v=k <;> simp [D,w,m]
  · intro v h w
    simp [D,e v h w]
  simp [D]

end Switch

end

end Twin.Rays
