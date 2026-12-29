import Twin.CollarCompare

namespace Twin.Collar
open Finset Direct

namespace Small
open Poly
variable (s : Spec) (C : ℕ)

theorem short (g : C<2*s.a) : Fast tape (regularBinary s C) := by
  have b := ((Binary.small Poly.raw (num _ (C+1))).atIndex (num _ 0)).eq (num _ C)
  have p := (Binary.rawModel (Binary.fast_flatten s)).fast (quick s C g)
  exact (b.and p).congr fun _ => (correct s C g _).symm

theorem binary_fast (g : C<2*s.a) : Fast tape (binary s C) := by
  have u := (Binary.rawModel (Binary.fast_flatten s)).fast (test_table s parser.wire)
  apply ((short s C g).and u).congr
  intro x
  have r : regularBinary s C x → (restrictions s (Poly.decode (Binary.flatten s x)).W ↔
      restrictions s (Poly.decode (Binary.expand x)).W) := by
    rintro ⟨a,b⟩
    obtain ⟨F,e,_,t⟩ := (Binary.recode _ _).mp b
    have y : Binary.expand x=F.code := by rw [Binary.expand,e];rfl
    rw [capped_code s t a e,y,decode_code,decode_code]
    rfl
  have b : binary s C x ↔ regularBinary s C x ∧
      restrictions s (Poly.decode (Binary.expand x)).W := by
    constructor
    · rintro ⟨a,b,c,d,e⟩
      exact ⟨⟨a,b,c,e⟩,d⟩
    rintro ⟨⟨a,b,c,e⟩,d⟩
    exact ⟨a,b,c,d,e⟩
  rw [b]
  exact and_congr_right r

def Deterministic (A : Language) :=
  ∃ f : Data → Data,Counter.Computes f ∧ ∀ x, (A x ↔ f x=[true]) ∧ (¬A x ↔ f x=[false])

theorem compile {A : Language} (h : Fast tape A) : Deterministic A := by
  classical
  let f := fun x => [decide (A x)]
  have e : Bits tape f := by
    refine ⟨num _ 1,?_⟩
    intro T V p v i l
    apply ((h.pull v).and l.zero).congr
    intro x
    unfold f flag
    cases i x <;> simp
  exact ⟨f,Relay.computes e,fun _ => by simp [f]⟩

end Small

end Twin.Collar
