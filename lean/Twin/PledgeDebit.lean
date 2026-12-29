import Twin.PledgeMix

namespace Twin.Pledge
open Finset Capsule Row
section

variable {s : Spec} {n C u v k l : ℕ} {V W U : Row n} {A B : Block s n}

def clip (s : Spec) (i : Fin n) : Row n := fun v => if v=i then s.a else 0

def charge (s : Spec) (i j : Fin n) (ok chosen : Bool) : Row n :=
  if ok then clip s j
  else if chosen then fun v => if v=i ∨ v=j then s.a else 0
  else clip s i

def owner (i j : Fin n) (ok : Bool) := if ok then j else i

open Mix
variable {i j : Fin n}

theorem allowed (r : Fin n) (h : r∈({i,j} : Finset _))
    (e : ∀ v,v∈({i,j} : Finset _) → V v=2*s.L → v=r) :
    Debit s {i,j} V (clip s r) 0 := by
  refine ⟨?_,?_,?_,r,by simp [clip]⟩
  · intro v
    by_cases a : v=r <;> simp [clip,a,h]
  · intro v g m
    simp [clip,e v g m]
  simp [clip]

theorem charged (s : Spec) (V : Row n) (i j : Fin n) (ne : i≠j) :
    Debit s {i,j} V (charge s i j false true) 1 := by
  let m := ({i,j} : Finset _)
  have e (v : Fin n) : charge s i j false true v=if v∈m then s.a else 0 := by
    simp [m,charge]
  refine ⟨?_,?_,?_,i,by simp [charge]⟩
  · intro v
    rw [e]
    split
    · exact Or.inr ⟨by assumption,rfl⟩
    exact Or.inl rfl
  · intro v h _
    rw [e,if_pos h]
  rw [show charge s i j false true=(fun v => if v∈m then s.a else 0) from funext e]
  rw [← sum_filter,show univ.filter (fun x => x∈m)=m by ext;simp]
  simp [m,ne]

theorem chosen (s : Spec) (V : Row n) (i j : Fin n) (ne : i≠j)
    (r z : Bool) (a : r=true → V i≠2*s.L) (b : z=false → V j≠2*s.L) :
    Debit s {i,j} V (charge s i j r z) (if z=true ∧ r=false then 1 else 0) ∧
    charge s i j r z (owner i j r)=s.a := by
  cases r
  · cases z
    · refine ⟨allowed i (by simp) ?_,if_pos rfl⟩
      intro v h w
      simp only [mem_insert,mem_singleton] at h
      exact h.resolve_right fun g => b rfl (g ▸ w)
    exact ⟨charged _ _ _ _ ne,if_pos (Or.inl rfl)⟩
  simp only [Bool.true_eq_false,and_false,↓reduceIte]
  refine ⟨allowed j (by simp) ?_,if_pos rfl⟩
  intro v h w
  simp only [mem_insert,mem_singleton] at h
  exact h.resolve_left fun g => a rfl (g ▸ w)

end
end Twin.Pledge

