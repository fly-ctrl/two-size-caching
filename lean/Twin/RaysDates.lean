import Twin.RaysMirror

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

def pair (u v x y : ℕ) (i j : ℕ) := i=u ∧ j=x ∨ i=v ∧ j=y

theorem pairClock (a : u<v) (b : x<y) : Clock (pair u v x y) u v x y := by
  refine ⟨.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_,?_⟩
  · unfold pair
    intros
    omega
  unfold pair
  intros
  omega

theorem slab (e : Alike s t) (c z : Bool) (V : Row n) :
    aligned (Plain.slab s c z V) (Plain.slab t c z V) := by
  intro u x
  have p := pairClock ((Plain.slab s c z V).moves u) ((Plain.slab t c z V).moves x)
  refine ⟨_,p,⟨Mirror.group (F:=Plain.set s c z V u) (G:=Plain.set t c z V x) ?_ ?_⟩⟩
  · simp only [Plain.set,pieces,e.h,e.m]
  intro i
  exact ⟨p.start,p.stop,rfl,rfl,by simp only [Plain.set,each,e.a,e.b]⟩

def four (s t : Spec) (u x : ℕ) (i j : ℕ) :=
  pair u (u+(s.x+s.y)) x (x+(t.x+t.y)) i j ∨ pair (u+s.x) (u+s.y) (x+t.x) (x+t.y) i j

theorem clock (e : Alike s t) (u x) :
    Clock (four s t u x) u (u+(s.x+s.y)) x (x+(t.x+t.y)) := by
  have := s.hx
  have := s.hy
  have := t.hx
  have := t.hy
  have := e.ab
  have := e.ba
  refine ⟨.inl (.inl ⟨rfl,rfl⟩),.inl (.inr ⟨rfl,rfl⟩),?_,?_⟩
  · unfold four pair
    intros
    omega
  rintro i j k l ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;> omega

theorem middle (s t : Spec) (M : Finset (Fin n)) (i) :
    four s t u x (Mix.mid s M u i) (Mix.mid t M x i) := by
  unfold Mix.mid
  split
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨rfl,rfl⟩)

end Axis

end

end Twin.Rays
