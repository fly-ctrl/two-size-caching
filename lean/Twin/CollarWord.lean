import Twin.CollarHistory

namespace Twin.Collar
open Finset Direct

variable {I : Type} [Fintype I]
abbrev Big (I : Type) [Fintype I] := Fin (Fintype.card I)
abbrev Obj (I : Type) [Fintype I] := I ⊕ Big I

def tick (L : Line I) : Obj I × Bool → ℕ
  | (.inl i,b) => Fintype.card I + L.atTime (i,b)
  | (.inr j,b) => (if b then 3 * Fintype.card I else 0) + j.val

def wrap (s : Spec) (L : Line I) : Line (Obj I) :=
  ⟨tick L,Sum.elim (fun _ => s.a) (fun _ => s.b)⟩

variable {s : Spec} {L : Line I} (a : Page L)

theorem dimensions : Fintype.card (Obj I) = 2*Fintype.card I := by
  simp [Obj,Big,Fintype.card_sum,two_mul]

include a
theorem inner (i : I) (b : Bool) :
    Fintype.card I ≤ tick L (.inl i,b) ∧ tick L (.inl i,b)<3*Fintype.card I := by
  have h := a.order.bound (i,b)
  simp only [Line.length] at h
  simp only [tick]
  omega

theorem distinct : Function.Injective (tick L) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  rcases i with i|i <;> rcases j with j|j
  · have t := a.order.unique (Nat.add_left_cancel (show Fintype.card I + L.atTime (i,b)=
        Fintype.card I + L.atTime (j,c) from h))
    cases t
    rfl
  · have z := inner a i b
    rw [h] at z
    cases c <;> simp [tick] at z
    omega
  · have z := inner a j c
    rw [← h] at z
    cases b <;> simp [tick] at z
    omega
  cases b <;> cases c <;> simp [tick,Fin.ext_iff] at h ⊢ <;> omega

theorem word (s : Spec) : (wrap s L).Word s := by
  refine ⟨?_,?_,distinct a,?_⟩
  · rintro (i|j)
    · exact Nat.add_lt_add_left (a.order.order i) _
    have := j.isLt
    change 0+j.val+1 ≤ 3*Fintype.card I+j.val
    omega
  · rintro ⟨(i|j),b⟩
    · have := inner a i b
      rw [Line.length,dimensions]
      change tick L (.inl i,b) < 2*Fintype.card I*2
      omega
    rw [Line.length,dimensions]
    cases b <;> simp [wrap,tick] <;> omega
  rintro (i|j)
  · exact .inl rfl
  exact .inr rfl

end Twin.Collar
