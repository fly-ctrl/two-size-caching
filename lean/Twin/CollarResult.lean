import Twin.CollarPad

namespace Twin.Collar
open Finset Direct

open Poly Counter Direct.Layout
variable (s : Spec) (C : ℕ)

def conforms (s : Spec) (C : ℕ) (F : File) :=
  F.C=C ∧ F.full s ∧ F.W.Twice s ∧ restrictions s F.W

theorem outputs (b : s.b≤C) (a : 2*s.a≤C) {A : Language} (h : TM.NP A) :
    ∃ F : Data → File, Reader tape F ∧
      (∀ x, conforms s C (F x) ∧ (A x ↔ strict s C (F x))) := by
  let k := C/s.a-2
  have w : C/s.a=k+2 := by
    have l := (Nat.le_div_iff_mul_le s.ha).mpr a
    unfold k
    omega
  obtain ⟨n,t,G,y,u,p,l,v⟩ := from_machine (C*s.cb) h
  refine ⟨_,Print.uniform s k C y u,fun x => ⟨?_,(v x).trans
    (equivalent (G x) s k C (t x) (p x) w b (l x)).symm⟩⟩
  let i : Id (G x) k := .inl (⟨0,p x⟩,Clock.head k)
  have g : present s (line (G x) s k) :=
    ⟨⟨.inl i,rfl⟩,⟨.inr ((indices (G x) k).bij i),rfl⟩⟩
  exact ⟨rfl,encoded_full s (labels (indices (G x) k)) (ordered (G x) s k) g b,
    Wire.twice (ordered (G x) s k).input_twice (labels (indices (G x) k)),arranged _ _ _ _ _⟩

theorem roundtrip (F : File) :
    binary s C (Binary.write (Binary.entries F)) ↔ strict s C F := by
  rw [binary,Binary.expand,Binary.inverse,and_iff_right (Binary.halves _).2.2]
  exact language_code _ _

theorem complete (b : s.b≤C) (a : 2*s.a≤C) :
    NPComplete (unary s C) ∧ NPComplete (binary s C) := by
  refine ⟨⟨member s C,fun _ h => ?_⟩,⟨binary_member s C,fun _ h => ?_⟩⟩
  · obtain ⟨F,y,g⟩ := outputs s C b a h
    exact ⟨_,Relay.computes y.code,fun x => (g x).2.trans (language_code _ _).symm⟩
  obtain ⟨F,y,g⟩ := outputs s C b a h
  exact ⟨_,Relay.computes (Binary.printed (Binary.list_term y)),fun x =>
    (g x).2.trans (roundtrip _ _ _).symm⟩

theorem two (A B : ℕ) (x : 0<A) (y : 0<B) :
    NPComplete (unary (Reduction.oneTwo A B x y) 2) ∧
    NPComplete (binary (Reduction.oneTwo A B x y) 2) :=
  complete _ _ le_rfl le_rfl

end Twin.Collar
