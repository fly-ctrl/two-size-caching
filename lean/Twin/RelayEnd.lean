import Twin.RelayTape

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

open Counter

theorem membership (s : Spec) (b : Bool) : TM.NP (storage s b) :=
  accepts (checkable s b) (guess_iff s b)

theorem complete (s : Spec) (b : Bool) : NPComplete (storage s b) :=
  ⟨membership s b,fun _ => lower s b⟩

def five (s : Spec) :=
  NPComplete (flow s) ∧ (∀ b,NPComplete (caching s b)) ∧ (∀ b,NPComplete (storage s b)) ∧
  ∀ A,TM.NP A → ∃ p w y, Computes p ∧ Computes w ∧ Computes y ∧
    ∀ x,Response s (A x) (p x) (w x) (y x)

theorem together (s : Spec) : five s := by
  refine ⟨⟨Counter.target s .path,?_⟩,fun b => ⟨Counter.target s (.cache b),?_⟩,
    complete s,fun _ => transducers s⟩
  · intro A a
    obtain ⟨p,_,_,h,_,_,g⟩ := transducers s a
    exact ⟨p,h,fun x => (g x).path⟩
  intro A a
  obtain ⟨_,w,_,_,h,_,g⟩ := transducers s a
  exact ⟨w,h,fun x => (g x).cache b⟩

theorem one_two (u v : ℕ) (hu : 0<u) (hv : 0<v) : five (Reduction.oneTwo u v hu hv) :=
  together _

theorem unit12 : five Capsule.binary := together _

end
end Twin.Relay

