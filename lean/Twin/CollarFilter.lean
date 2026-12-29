import Twin.CollarInstance

namespace Twin.Collar
open Finset Direct

open Poly
variable {D : Type} {R : D → Env} (s : Spec) (C : ℕ)

theorem test_table {W : D → Wire} (a : Raw R W) :
    Fast R (fun x => restrictions s (W x)) := by
  have u := a.sizes.len
  have v := a.trace.len
  have l := u.div (num R 2)
  refine (u.eq ((num _ 2).mul l)).and ((v.eq ((num _ 4).mul l)).and
    ((u.all ?_).and ((l.all ?_).and ((v.sub (num _ 1)).all ?_))))
  · intro T V p r i h
    exact (a.sizes.get r h).eq ((h.lt (r l)).ite (num _ _) (num _ _))
  · intro T V p r i h
    have y := (r l).add h
    have z := ((num _ 3).mul (r l)).add h
    exact ((a.trace.get r h).eq y).and ((a.trace.get r z).eq y)
  intro T V p r i h
  exact (a.trace.get r h).ne (a.trace.get r h.succ)

theorem guard {P : Data → Prop} {A B : Language} (p : Fast tape P)
    (m : TM.NP B) (b : ¬B []) (g : ∀ x,A x ↔ P x ∧ B x) : TM.NP A := by
  classical
  let y := fun x => if P x then x else []
  have v : Bits tape y := by
    refine ⟨(p.ite Poly.raw.len (num _ 0)).congr fun x => ?_,?_⟩
    · unfold y
      split <;> rfl
    intro T V q r i e
    apply ((p.pull r).and (Poly.raw.get r e)).congr
    intro x
    by_cases h : P (q x)
    · simp [y,h]
    simp [y,h,flag]
  apply Binary.closed v m
  intro x
  rw [g]
  by_cases h : P x
  · simp [y,h]
  simp [y,h,b]

def unary (s : Spec) (C : ℕ) := language (strict s C)

theorem member : TM.NP (unary s C) := by
  have l := (parser.cap.eq (num _ C)).and (test_table s parser.wire)
  refine guard l (Binary.old s (some true) true).1 ?_ ?_
  · intro a
    obtain ⟨F,r,_⟩ := (Binary.recode [] _).mp a
    cases r
  intro x
  simp only [unary,language,strict,Binary.target]
  tauto

end Twin.Collar
