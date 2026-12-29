import Twin.RaysBoundary

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

def base (s : Spec) := min s.x s.y
def small (s : Spec) (D : ℕ) := D<base s*s.a
def cost (s : Spec) (E M : ℕ) := base s*E+change s*M
def within (s : Spec) (M : ℕ) :=
  if s.y<s.x then M+s.a<s.L else M<s.L
def form (s : Spec) (D n : ℕ) := ∃ E M,M≤n ∧ D=cost s E M

structure Safe (s : Spec) (D n : ℕ) : Prop where
  short : small s D
  bound : ∀ E M,M≤n → D=cost s E M → within s M

theorem small.part (h : small s D) (u : d≤D) : small s d := u.trans_lt h

theorem within.part (h : within s D) (u : d≤D) : within s d := by
  unfold within at h ⊢
  split <;> split at h <;> omega

theorem cost.add (s : Spec) (e f g h : ℕ) :
    cost s e f+cost s g h=cost s (e+g) (f+h) := by unfold cost;ring

theorem form.add (h : form s d a) (p : form s k b) : form s (d+k) (a+b) := by
  obtain ⟨i,j,x,rfl⟩ := h
  obtain ⟨l,m,y,rfl⟩ := p
  exact ⟨_,_,Nat.add_le_add x y,cost.add ..⟩

theorem Safe.split (q : Safe s (d+k) (a+b)) (h : form s d a) (p : form s k b) :
    Safe s d a ∧ Safe s k b := by
  refine ⟨⟨q.short.part (by omega),?_⟩,⟨q.short.part (by omega),?_⟩⟩
  · intro i j x u
    obtain ⟨l,m,y,g⟩ := p
    exact (q.bound (i+l) (j+m) (by omega) (by rw [u,g,cost.add])).part (by omega)
  intro i j x u
  obtain ⟨l,m,y,g⟩ := h
  exact (q.bound (l+i) (m+j) (by omega) (by rw [u,g,cost.add])).part (by omega)

theorem small.limit (u : small s (cost s e f)) : e<s.a := by
  apply Nat.lt_of_mul_lt_mul_left (a:=base s)
  exact lt_of_le_of_lt (Nat.le_add_right _ _) u

end Border

end

end Twin.Rays
