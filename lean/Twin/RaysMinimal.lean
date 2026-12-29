import Twin.RaysComplete

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

def corner (s : Spec) (r : Bool) (e k : ℕ) :=
  if r then (e=s.b ∧ k=0) ∨ (e=s.a ∧ k=1) ∨ (e=0 ∧ k=s.b) ∨
    (s.b<2*s.a ∧ e=s.b-s.a ∧ k=s.b-1)
  else (e=s.a ∧ k=0) ∨ (e=0 ∧ k=s.a)

theorem closure (s : Spec) (r : Bool) (e k) :
    frontier s r e k ↔ ∃ x y,corner s r x y ∧ x≤e ∧ y≤k := by
  have := s.ha
  have := s.hab
  constructor
  · cases r
    · rintro (z|z)
      · exact ⟨s.a,0,.inl ⟨rfl,rfl⟩,z,by omega⟩
      exact ⟨0,s.a,.inr ⟨rfl,rfl⟩,by omega,z⟩
    rw [frontier,if_pos rfl]
    rintro (h|⟨u,v⟩|h|⟨h,u,v⟩)
    · exact ⟨s.b,0,.inl ⟨rfl,rfl⟩,h,by omega⟩
    · exact ⟨s.a,1,.inr (.inl ⟨rfl,rfl⟩),u,v⟩
    · exact ⟨0,s.b,.inr (.inr (.inl ⟨rfl,rfl⟩)),by omega,h⟩
    exact ⟨_,_,.inr (.inr (.inr ⟨h,rfl,rfl⟩)),u,v⟩
  rintro ⟨a,b,h,u,v⟩
  cases r <;> simp only [frontier,corner,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

theorem antichain {x y : ℕ} (h : corner s r e k) (g : corner s r x y)
    (a : x≤e) (b : y≤k) : x=e ∧ y=k := by
  have := s.ha
  have := s.hab
  cases r <;> simp only [corner,Bool.false_eq_true,↓reduceIte] at h g <;> omega

theorem minimal (s : Spec) (r : Bool) (e k) :
    corner s r e k ↔ frontier s r e k ∧
      ∀ x y,frontier s r x y → x≤e → y≤k → x=e ∧ y=k := by
  constructor
  · intro h
    refine ⟨(closure ..).mpr ⟨_,_,h,le_rfl,le_rfl⟩,?_⟩
    intro x y g a b
    obtain ⟨u,v,z,l,m⟩ := (closure ..).mp g
    have := antichain h z (l.trans a) (m.trans b)
    omega
  rintro ⟨h,g⟩
  obtain ⟨x,y,f,a,b⟩ := (closure ..).mp h
  obtain ⟨rfl,rfl⟩ := g x y ((closure ..).mpr ⟨_,_,f,le_rfl,le_rfl⟩) a b
  exact f

end Border

end

end Twin.Rays
