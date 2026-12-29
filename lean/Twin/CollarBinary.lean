import Twin.CollarFilter

namespace Twin.Collar
open Finset Direct

open Poly Binary
variable (s : Spec) (C : ℕ)

def binary (s : Spec) (C : ℕ) : Language :=
  fun x => shape x ∧ unary s C (Binary.expand x)

def observe (s : Spec) (C : ℕ) (x : Data) :=
  cell (restrict (C+1) (parse x)) 0=C ∧ restrictions s (Poly.decode (flatten s x)).W

theorem fast : Fast tape (observe s C) := by
  have b := (small Poly.raw (num _ (C+1))).atIndex (num _ 0)
  exact (b.eq (num _ C)).and ((rawModel (fast_flatten s)).fast (test_table s parser.wire))

theorem sample {x : Data} (r : shape x) {F : File} (q : parse x=entries F)
    (h : Relay.placed s true F) : observe s C x ↔ F.C=C ∧ restrictions s F.W := by
  have t : target s (some true) true F := h
  have y := (shortened t).1
  have z : flatten s x=(lowerFile F (Binary.limit s (total F))).code := by
    unfold shape at r
    rw [flatten,if_pos r,q,Binary.reduce]
    exact congrArg pack y
  rw [observe,z,decode_code,q]
  change (min (C+1) F.C = C ∧ restrictions s F.W) ↔ _
  exact and_congr (by omega) Iff.rfl

theorem accepted (x : Data) :
    binary s C x ↔ observe s C x ∧ standard s (some true) true x := by
  rw [binary,standard,and_left_comm (a:=observe s C x)]
  apply and_congr_right
  intro v
  rw [unary,Binary.expand,recode,recode]
  constructor
  · rintro ⟨F,e,p,u,g⟩
    exact ⟨(sample s C v e g).mpr ⟨p,u⟩,F,e,g⟩
  rintro ⟨a,F,e,g⟩
  exact ⟨F,e,((sample s C v e g).mp a).1,((sample s C v e g).mp a).2,g⟩

theorem binary_member : TM.NP (binary s C) := by
  apply guard (fast s C) (Binary.member s (some true) true) _ (accepted s C)
  intro v
  obtain ⟨F,e,_⟩ := (recode [] _).mp v.2
  cases e

end Twin.Collar
