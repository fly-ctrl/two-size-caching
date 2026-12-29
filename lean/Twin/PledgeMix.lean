import Twin.PledgePlain

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {n C u v k l : ℕ} {V W U : Row n} {A B : Block s n}

open Mix
def merge (s : Spec) (M : Finset (Fin n)) (V F : Row n) (r : Fin n) :
    Plan (block s M) := fun t => ⟨pick s M V F t,whereAt s M V F r t⟩

variable {M : Finset (Fin n)} {F : Row n}

theorem merged (h : Debit s M V F k) (b : banded s C V) {r} (c : F r=s.a) :
    Good (merge s M V F r) C V V k := by
  intro u
  refine ⟨⟨h.homes u b c,?_,?_⟩, h.value u b⟩
  · rintro ((i|i)|i) _ a
    · exact ((h.first b u).window (V:=V) (fun v => Nat.sub_le (V v) (F v)) i).2
    · exact ((interior s M u i.1).1.ne' a).elim
    exact (slot_inside s b r).2.trans (increasing _ (Nat.succ_le_succ r.isLt.le))
  rintro ((i|i)|i) _ a
  · change mid s M u i.1=u+(s.x+s.y) at a
    rw [← add_assoc] at a
    exact ((interior s M u i.1).2.ne a).elim
  · exact ((last_supply b M u).window (V:=V) (fun _ => le_rfl) i).1
  change u+s.x=u+(s.x+s.y) at a
  have := s.hy
  omega

end
end Twin.Pledge

