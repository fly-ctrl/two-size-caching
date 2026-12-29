import Twin.SeamStart

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}
abbrev firstState (s : Spec) (V : Panel v) := Plain.state s false (capacity s v) (raised v) V

theorem raised_le (i : Fin (Cols v)) : raised v i ≤ 2 := by
  unfold raised first weight
  split_ifs <;> omega

theorem inclusive (i : Fin (Cols v)) : first v i≤raised v i := by
  unfold raised first weight
  split_ifs <;> omega

theorem general (h : firstState s V) : Filled s V :=
  ⟨h.1,fun i => (h.2.1 i).trans (Nat.mul_le_mul_right _ (raised_le i)),h.2.2⟩

theorem prefix_limit (h : firstState s V) (g : pre V 1<2*s.L) (k) (u : k≤v) :
    pre V (2*k)<3*k*s.L+s.L := by
  induction k with
  | zero => simpa using s.L_pos
  | succ k ih =>
    let i : Fin v := ⟨k,u⟩
    have r : pre V (2*(k+1))=pre V (2*k)+V (side i false)+V (side i true) := pair_sum V i
    rw [r,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    by_cases a : k=0
    · have b : pre V 1=V (side i false) := by
        have b := left_col V i
        rw [show i.val=0 from a] at b
        simpa using b
      have z : pre V (2*k)=0 := by simp [a]
      have d := (general h).high (side i true)
      omega
    have b := ih (by omega)
    have l := (general h).high (side i false)
    have m := h.2.1 (side i true)
    have x : (side i true).val ≠ 1 := by simp only [side,i,↓reduceIte];omega
    rw [raised,if_neg x,first,weight_side,if_pos rfl,one_mul] at m
    omega

theorem correct {e : Triple v} (h : firstState s V) (g : pre V 1<2*s.L)
    (q : tested s false e V U) (f : descent U (stop s v)) : fixed s U := by
  obtain ⟨M,X,N,Y,P,a,b,c⟩ := q
  intro k e
  have j : pre M (2*k) ≤ 3*k*s.L :=
    a.down (.inr (by unfold Cols;omega)) (dvd_mul_left _ _) (prefix_limit h g _ e)
  have w := (a.closing.trans (b.next.trans c.next)) (2*k) (by omega)
  have l : pre (stop s v) (2*k) = 3*k*s.L := grid_fixed _ _ _ k e
  have := f (2*k) (by omega)
  omega

end
end Twin.Seam
