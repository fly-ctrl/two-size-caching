import Twin.BinaryMembership

namespace Twin.Binary
open Finset Poly
section

open Counter Capsule Capsule.CNF Relay
structure Certificates (s : Spec) (A : Prop) (p w y t : Data) : Prop where
  ready : shape p ∧ shape w ∧ shape y ∧ shape t
  joint : Pledge.Outputs s A (expand p) (expand w) (expand y) (expand t)

def select (p w : Data) (m : Option Bool) :=
  match m with | none => p | some _ => w

theorem criterion {s : Spec} {A : Prop} {p w y t : Data} (u : Certificates s A p w y t)
    (m : Option Bool) (b : Bool) : A ↔ standard s m b (select p w m) := by
  cases m with
  | none =>
    rw [standard,and_iff_right (show shape (select p w none) from u.ready.1)]
    cases b
    · exact u.joint.1.path
    exact u.joint.2.1
  | some g =>
    rw [standard,and_iff_right (show shape (select p w (some g)) from u.ready.2.1)]
    cases b
    · exact u.joint.1.cache g
    exact u.joint.1.aligned g

theorem solve {v : ℕ} (s : Spec) (g : Source v) :
    Certificates s (∃ x,CNF.sat g x)
      (write (entries (pathFile s g))) (write (entries (cacheFile s g)))
      (write (loadFile s g)) (write (Pledge.answer s g)) := by
  refine ⟨⟨(halves _).2.2,(halves _).2.2,(halves _).2.2,(halves _).2.2⟩,?_⟩
  simp only [expand,inverse]
  exact Pledge.supplied s g

theorem sorted {v : ℕ} (s : Spec) (g : Source v) :
    Certificates s (∃ x,CNF.sat g x)
      (write (entries (exportPath s g))) (write (entries (exportCache s g)))
      (write (exportLP s g)) (write (Pledge.answer s g)) := by
  rw [export_lp,export_path,export_cache]
  exact solve s g

end
end Twin.Binary
