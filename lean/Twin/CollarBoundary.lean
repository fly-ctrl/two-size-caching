import Twin.CollarBit

namespace Twin.Collar
open Finset Direct

open Poly Counter Small
variable (s : Spec) (C : ℕ)

abbrev regularUnary (s : Spec) (C : ℕ) := language (slice s C)

theorem regular_mem : TM.NP (regularUnary s C) ∧ TM.NP (regularBinary s C) := by
  constructor
  · refine guard (parser.cap.eq (num _ C)) (Binary.old s (some true) true).1 ?_ ?_
    · intro a
      obtain ⟨F,r,_⟩ := (Binary.recode [] _).mp a
      cases r
    exact fun _ => and_left_comm
  have z := ((Binary.small Poly.raw (num _ (C+1))).atIndex (num _ 0)).eq (num _ C)
  refine guard z (Binary.member s (some true) true) ?_ ?_
  · intro v
    obtain ⟨F,e,_⟩ := (Binary.recode [] _).mp v.2
    cases e
  intro x
  rw [regularBinary,Binary.standard,id_eq,and_left_comm
    (a:=cell (Binary.restrict (C+1) (Binary.parse x)) 0=C)]
  apply and_congr_right
  intro _
  rw [Binary.expand,Binary.recode,Binary.recode]
  constructor
  · rintro ⟨F,e,c,h⟩
    refine ⟨?_,F,e,h⟩
    rw [e]
    change min (C+1) F.C=C
    omega
  rintro ⟨y,F,e,h⟩
  rw [e] at y
  change min (C+1) F.C=C at y
  exact ⟨F,e,by omega,h⟩

theorem usual (b : s.b≤C) (a : 2*s.a≤C) :
    NPComplete (regularUnary s C) ∧ NPComplete (regularBinary s C) := by
  refine ⟨⟨(regular_mem s C).1,fun _ h => ?_⟩,⟨(regular_mem s C).2,fun _ h => ?_⟩⟩
  · obtain ⟨F,y,g⟩ := outputs s C b a h
    refine ⟨_,Relay.computes y.code,fun x => ?_⟩
    rw [regularUnary,language_code,(g x).2,strict,and_iff_right (g x).1.1,
      and_iff_right (g x).1.2.2.2,slice,and_iff_right (g x).1.1]
  obtain ⟨F,y,g⟩ := outputs s C b a h
  refine ⟨_,Relay.computes (Binary.printed (Binary.list_term y)),fun x => ?_⟩
  rw [regularBinary,Binary.expand,Binary.inverse,and_iff_right (Binary.halves _).2.2]
  change _ ↔ language _ (F x).code
  rw [language_code,(g x).2,strict,and_iff_right (g x).1.1,
    and_iff_right (g x).1.2.2.2,slice,and_iff_right (g x).1.1]

theorem boundary (b : s.b≤C) :
    (C<2*s.a → Deterministic (unary s C) ∧ Deterministic (binary s C) ∧
      Deterministic (regularUnary s C) ∧ Deterministic (regularBinary s C)) ∧
    (2*s.a≤C → NPComplete (unary s C) ∧ NPComplete (binary s C) ∧
      NPComplete (regularUnary s C) ∧ NPComplete (regularBinary s C)) :=
  ⟨fun h => ⟨compile (unary_fast s C h),compile (binary_fast s C h),
    compile (quick s C h),compile (short s C h)⟩,
    fun h => ⟨(complete s C b h).1,(complete s C b h).2,usual s C b h⟩⟩

end Twin.Collar
