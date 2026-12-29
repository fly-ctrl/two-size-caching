import Twin.SeamNames

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Twin.Mist
variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}

def hybrid (s : Spec) (v : ℕ) : Panel v :=
  fun i => if i.val<2 then middle s v i else start s v i

theorem first_two (s : Spec) (v : ℕ) (i) (a : i≤2) :
    pre (hybrid s v) i=pre (middle s v) i := by
  apply sum_congr rfl
  intro j _
  split
  next e => exact if_pos (e.trans_le a)
  exact rfl

theorem from_two (s : Spec) (v : ℕ) (i) (a : 2≤i) (m : 0<v) :
    pre (hybrid s v) i=pre (start s v) i := by
  induction i,a using Nat.le_induction with
  | base =>
    rw [first_two _ _ _ le_rfl]
    exact (middle_fixed s 1 m).trans ((grid_fixed s (v:=v) (fun _ => true) 0 1 m).symm)
  | succ i e ih =>
    by_cases z : i<Cols v
    · let j : Fin (Cols v) := ⟨i,z⟩
      rw [show i=j.val from rfl,pre_step,pre_step]
      exact congrArg₂ Nat.add ih (if_neg e.not_gt)
    rw [pre_end _ (show Cols v≤i+1 by omega),pre_end _ (show Cols v≤i+1 by omega)]
    rwa [pre_end _ (show Cols v≤i by omega),pre_end _ (show Cols v≤i by omega)] at ih

theorem upper_middle (s : Spec) (v : ℕ) (m : 0<v) : below (hybrid s v) (middle s v) := by
  intro i
  rcases le_total i 2 with h|h
  · rw [first_two s v _ h]
  rw [from_two s v i h m]
  exact (limits s v _).2

theorem fixed_tail (s : Spec) (v : ℕ) (i : Fin (Cols v)) (a : 2≤i.val) :
    s.b∣hybrid s v i := by
  rw [hybrid,if_neg a.not_gt]
  exact (full.core (grid_ok s _ _)).dvd i

theorem allowed (s : Spec) (v : ℕ) (m : 0<v) :
    Slab.Ready s false (capacity s v) (raised v) (hybrid s v) := by
  have a := grid_ok s (v:=v) (fun _ => true) 0
  refine ⟨?_,?_,?_,fun i k => fixed_tail s v i (by omega)⟩
  · rw [← pre_all,from_two _ _ _ (by omega) m,pre_all]
    exact a.1
  · intro i
    rw [hybrid]
    split
    · exact (profile s v).low i
    have u : start s v i=s.L ∨ start s v i=2*s.L := a.2 i
    omega
  intro i
  rw [hybrid]
  split
  next lt =>
    have y : raised v i=2 := by
      by_cases b : i.val=1
      · simp [raised,b]
      have z : i.val=0 := by omega
      simp [raised,first,weight,z,m]
    rw [y]
    exact (profile s v).high i
  exact Nat.mul_le_mul_right _ (inclusive i)

end
end Twin.Seam
