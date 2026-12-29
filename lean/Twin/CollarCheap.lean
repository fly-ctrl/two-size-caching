import Twin.CollarBest

namespace Twin.Collar
open Finset Direct

namespace Small
open Poly
variable {D : Type} {R : D → Env} (s : Spec) (C : ℕ)

theorem cheap {F : D → File} (a : Reader R F) :
    Easy R (fun x => payment s (F x)) := by
  apply a.m.collect
  intro T V p h t e
  have r := ((num _ 0).lt e).and ((a.sym h (e.sub (num _ 1))).eq (a.sym h e))
  exact r.ite (num _ 0) ((a.size h (a.sym h e)).fee s)

def slice (s : Spec) (C : ℕ) (F : File) := F.C=C ∧ Relay.placed s true F

theorem gate (g : C<2*s.a) (F : File) :
    slice s C F ↔ F.C=C ∧ F.full s ∧ F.W.Twice s ∧ payment s F≤F.Z := by
  unfold slice Relay.placed
  apply and_congr_right
  intro f
  apply and_congr_right
  intro u
  apply and_congr_right
  rintro ⟨h,z⟩
  rw [charge s F h,← decide_cost (by rwa [f]) z.1 u.1]
  exact ⟨fun ⟨_,e⟩ => e,fun e => ⟨_,e⟩⟩

theorem quick (g : C<2*s.a) :
    Fast tape (language (slice s C)) := by
  have b := (parser.full s).and ((parser.typed s).and ((cheap s parser).le parser.bound))
  exact (is_code.and ((parser.cap.eq (num _ C)).and b)).congr fun x =>
    and_congr Iff.rfl (gate s C g _).symm

theorem unary_fast (g : C<2*s.a) : Fast tape (unary s C) := by
  refine ((quick s C g).and (test_table s parser.wire)).congr fun x => ?_
  simp only [language,slice,unary,strict]
  tauto
end Small

end Twin.Collar
