import Twin.RaysDates

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

theorem mix (e : Alike s t) (M : Finset (Fin n)) :
    aligned (Mix.block s M) (Mix.block t M) := by
  intro u x
  have p := clock e u x
  have f : Mirror (four s t u x)
      (Copy.group (Mix.first s M u)) (Copy.group (Mix.first t M x)) := by
    refine Mirror.group ?_ ?_
    · simp only [Mix.first,e.h,e.m]
    intro i
    exact ⟨p.start,middle s t M i,rfl,rfl,by simp only [Mix.first,e.a,e.b]⟩
  have l : Mirror (four s t u x)
      (Copy.group (Mix.last s M u)) (Copy.group (Mix.last t M x)) := by
    refine Mirror.group ?_ ?_
    · simp only [Mix.last,e.h,e.m]
    intro i
    refine ⟨middle s t M i,?_,rfl,rfl,by simp only [Mix.last,e.a,e.b]⟩
    simp only [Mix.last,Mix.finish,add_assoc]
    exact p.stop
  have g : Mirror (four s t u x)
      ⟨Mix.back s n u,fun _ => true⟩ ⟨Mix.back t n x,fun _ => true⟩ :=
    ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ =>
      ⟨p.start,.inr (.inl ⟨rfl,rfl⟩),rfl,rfl,e.a⟩⟩
  exact ⟨_,p,⟨(f.plus l).plus g⟩⟩

end Axis

end

end Twin.Rays
