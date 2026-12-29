import Twin.MistPanel

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable (s : Spec) (v : ℕ)

theorem limits (r : ℕ) :
    pre (stop s v) r≤pre (middle s v) r ∧ pre (middle s v) r≤pre (start s v) r := by
  unfold stop start
  by_cases a : r≤2*v
  · let i := r/2
    have e : i≤v := by dsimp [i];omega
    have : r=2*i ∨ (i<v ∧ r=2*i+1) := by dsimp [i];omega
    rcases this with h|⟨lt,h⟩
    · rw [h,grid_fixed _ _ _ _ e,middle_fixed s i e,grid_fixed _ _ _ _ e]
      exact ⟨le_rfl,le_rfl⟩
    let j : Fin v := ⟨i,lt⟩
    rw [show r=2*j.val+1 from h,left_col,left_col,left_col,grid_fixed _ _ _ _ e,
      middle_fixed s i e,grid_fixed _ _ _ _ e,first_side]
    have := s.a_le
    simp only [grid,weight_side,Bool.true_eq_false,↓reduceIte,one_mul]
    omega
  by_cases b : Cols v≤r
  · rw [pre_end _ b,pre_end _ b,pre_end _ b,pre_all,pre_all,pre_all,middle_sum,grid_sum,grid_sum]
    exact ⟨le_rfl,le_rfl⟩
  have g : r=2*v+1 ∨ r=2*v+2 := by unfold Cols at b;omega
  rcases g with rfl|rfl
  · rw [tail0,tail0,tail0,grid_fixed _ _ _ _ le_rfl,middle_fixed s v le_rfl,
      grid_fixed _ _ _ _ le_rfl,thirds]
    simp [grid,weight_tag]
    omega
  rw [tail1,tail1,tail1,tail0,tail0,tail0,grid_fixed _ _ _ _ le_rfl,middle_fixed s v le_rfl,
    grid_fixed _ _ _ _ le_rfl,thirds,thirds]
  simp [grid,weight_tag]
  omega

def anchor (x : Bits v) (p : Fin 3) :
    Ink (Plain.slab s false false (weight x p)) (capacity s v)
    (grid s x p) (grid s x p) .frozen := by
  have a (i) : s.b ∣ grid s x p i := (full.core (grid_ok s x p)).dvd i
  refine Slab.Ready.frozen (c:=false) (W:=weight x p) ⟨grid_sum s x p,?_,fun _ => le_rfl,fun i _ => a i⟩ _ a
  intro i
  have := (grid_ok s x p).2 i
  omega

end
end Twin.Mist
