import Twin.RaysOffset

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Mix
variable {V W : Row n} {M : Finset (Fin n)} {i j : Fin n}
    (z : Switch s M V W i j) (t : ℕ)

variable (h : Half s V M i j) (c : banded s C V)

def reserve (s : Spec) (M : Finset (Fin n)) (V : Row n) (j : Fin n) (t)
    (u : Copy.Ix (Mix.first s M t)) :=
  Copy.location (Mix.first s M t) (V-hole s j) V u + hole s j u.1

include h c

theorem reserved (u : Copy.Ix (Mix.first s M t)) :
    window V u.1 (reserve s M V j t u) ((Mix.first s M t).task u.1).d := by
  have p := (supply t h c).range V u
  rw [Pi.sub_apply] at p
  rw [window,reserve,pre_step]
  have := fits h u.1
  omega

theorem occupied : Stored (Copy.group (Mix.first s M t)) C
    (Copy.get _ (V-hole s j)) (reserve s M V j t) := by
  let B := Mix.first s M t
  have q := supply t h c
  have z := q.seated (fun _ => Nat.sub_le _ _) c (size_first _ _ _)
  refine ⟨?_,?_,?_⟩
  · intro u
    refine ⟨?_,(reserved t h c u).2.trans ((pre_le _ _).trans_eq c.1)⟩
    apply dvd_add (z.cell u).1
    change (B.task u.1).d∣hole s j u.1
    by_cases k : u.1=j
    · simp [B,k,hole,Mix.first,h.late]
    simp [hole,k]
  · intro u v ne x y
    by_cases e : u.1=v.1
    · have g := z.free u v ne x y
      unfold reserve
      rw [e]
      unfold Capsule.loose Apart at g ⊢
      rcases g with (g|g)|g <;> first | exact Or.inr g | (left;omega)
    exact .inl ((reserved t h c u).apart (reserved t h c v) e)
  intro u x
  have g := (q.available u.1).1
  have k : u.2.val≠0 := by simp only [Copy.get,decide_eq_false_iff_not] at x;omega
  let v : Copy.Ix B := ⟨u.1,⟨0,lt_of_le_of_lt (Nat.zero_le _) u.2.isLt⟩⟩
  refine ⟨decide_eq_false k,v,by simp [v,B,Copy.group],decide_eq_true g,rfl,?_⟩
  change Copy.get _ _ u=false at x
  simp [reserve,Copy.location,x,v,B]

end Border

end

end Twin.Rays
