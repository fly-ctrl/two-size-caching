import Twin.CapsuleHome

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {s : Spec} {n C : ℕ} {V : Row n} {i j : Fin n}

theorem pay_one (b : banded s C V) (a : V i≠2*s.L ∨ V j≠2*s.L) :
    (block s {i,j}).Plan C V V 0 := by
  have g : ∃ k : Fin n,k∈({i,j} : Finset (Fin n)) ∧
      ∀ v,v∈({i,j} : Finset (Fin n)) → V v=2*s.L → v=k := by
    rcases a with h|h
    · refine ⟨j,by simp,?_⟩
      intro v e u
      simp only [mem_insert,mem_singleton] at e
      exact e.resolve_left (fun r => h (r ▸ u))
    refine ⟨i,by simp,?_⟩
    intro v e u
    simp only [mem_insert,mem_singleton] at e
    exact e.resolve_right (fun r => h (r ▸ u))
  obtain ⟨k,m,e⟩ := g
  let F : Row n := fun v => if v=k then s.a else 0
  refine Debit.plan (F:=F) ⟨?_,?_,?_,k,by simp [F]⟩ b
  · intro v
    by_cases a : v=k <;> simp [F,a,m]
  · intro v h w
    simp [F,e v h w]
  simp [F]

theorem pay_two (b : banded s C V) (ne : i≠j) :
    (block s {i,j}).Plan C V V 1 := by
  let F : Row n := fun v => if v∈({i,j} : Finset (Fin n)) then s.a else 0
  refine Debit.plan (F:=F) ⟨?_,?_,?_,i,by simp [F]⟩ b
  · intro v
    by_cases a : v∈({i,j} : Finset (Fin n)) <;> simp only [F,a,↓reduceIte] <;> simp
  · intro v h _
    simp only [F,h,↓reduceIte]
  unfold F
  rw [← sum_filter]
  rw [show univ.filter (fun x => x∈({i,j} : Finset (Fin n)))=({i,j} : Finset (Fin n)) by ext;simp]
  simp [ne]
end Mix

end Twin.Capsule
