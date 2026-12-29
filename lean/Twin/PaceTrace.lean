import Twin.PaceLiftStep

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

namespace Machine
variable {M : Machine} {x : Seed} {e : ℕ → Panel x}
theorem point_first (a : M.Checks x e) : points x M.first (e 0) := by
  intro i
  obtain ⟨u,v⟩ := (a.1 _ (Nat.zero_le _) i).2.2.1 rfl
  rw [record,header_first]
  exact congrArg₂ Box.mk u (v.trans (x.clear _).symm)

theorem path (a : M.Checks x e) {t : ℕ} (h : t≤x.T) :
    ∃ y : ℕ → Config, y 0=M.first ∧
      (∀ i, i<t → y (i+1)=y i ∨ M.step x (y i) (y (i+1))) ∧ points x (y t) (e t) := by
  induction t with
  | zero => exact ⟨fun _ => M.first,rfl,by simp,point_first a⟩
  | succ t ih =>
    obtain ⟨y,l,u,p⟩ := ih (by omega)
    obtain ⟨d,b,v⟩ := next_point a h p
    refine ⟨fun j => if j=t+1 then d else y j,by simp [l],?_,by simpa⟩
    intro i hi
    dsimp only
    rw [if_neg (by omega : i≠t+1)]
    by_cases z : i=t
    · subst i
      simpa only [↓reduceIte] using b
    rw [if_neg (by omega)]
    exact u _ (by omega)

theorem finish (a : M.Checks x e) : M.success x := by
  obtain ⟨y,l,b,p⟩ := path a le_rfl
  apply M.erase_idle x (e:=y)
  refine ⟨l,b,?_⟩
  have g := (a.1 _ le_rfl ⟨0,x.many⟩).2.2.2 rfl
  rw [p _] at g
  exact g
end Machine

end Desk

end
end Twin.Pace

