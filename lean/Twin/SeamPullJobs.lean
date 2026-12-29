import Twin.SeamLimits

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
namespace Joint
variable (h : Joint s L M n m)
variable {p : I → Bool} {q : J → Bool} {e : (I⊕J) × Bool}
include h

theorem left_copy {i} (g : atEvent (merge L M n m) (Sum.elim p q) e (.inl i)) :
    ∃ t, L.atTime t = Sum.elim (fun r => L.atTime (r,e.2)) (fun _ => n-1) e.1 ∧
      atEvent L p t i := by
  rcases e with ⟨r|r,u⟩
  · refine ⟨(r,u),rfl,?_⟩
    change atEvent _ _ (inL J (r,u)) _ at g
    rcases g with b|b
    · exact .inl (Sum.inl.inj b)
    exact .inr ⟨(left_at _ _).mp b.1,b.2⟩
  change atEvent _ _ (inR I (r,u)) _ at g
  have z := g.resolve_left (by simp [inR])
  have a := ((h.last _ _).mp z.1).2
  have b := h.all_left i
  have c : L.r i < length I := h.left.bound (i,true)
  obtain ⟨t,d,_⟩ := h.left.covers (n-1) (by omega)
  exact ⟨t,d,.inr ⟨by rw [d];unfold active;omega,z.2⟩⟩

theorem right_copy {j} (g : atEvent (merge L M n m) (Sum.elim p q) e (.inr j)) :
    ∃ t, M.atTime t = Sum.elim (fun _ => m-1) (fun r => M.atTime (r,e.2)) e.1 ∧
      atEvent M q t j := by
  rcases e with ⟨r|r,u⟩
  · change atEvent _ _ (inL J (r,u)) _ at g
    have z := g.resolve_left (by simp [inL])
    have a := ((h.first _ _).mp z.1).2
    have b := h.all_right j
    have c : M.r j < length J := h.right.bound (j,true)
    obtain ⟨t,d,_⟩ := h.right.covers (m-1) (by omega)
    exact ⟨t,d,.inr ⟨by rw [d];unfold active;omega,z.2⟩⟩
  refine ⟨(r,u),rfl,?_⟩
  change atEvent _ _ (inR I (r,u)) _ at g
  rcases g with b|b
  · exact .inl (Sum.inr.inj b)
  exact .inr ⟨(h.right_at _ _).mp b.1,b.2⟩
end Joint

end
end Twin.Seam

