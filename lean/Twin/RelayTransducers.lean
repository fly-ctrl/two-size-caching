import Twin.RelayResult

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

theorem computes {f : Data → Data} (u : Poly.Bits tape f) : Counter.Computes f := by
  obtain ⟨P,rfl⟩ := programs u
  exact Counter.printer_time P

theorem transducers (s : Spec) {A : Language} (h : TM.NP A) :
    ∃ p w y, Counter.Computes p ∧ Counter.Computes w ∧ Counter.Computes y ∧
      ∀ x,Response s (A x) (p x) (w x) (y x) := by
  obtain ⟨r,L,u,b⟩ := TM.local_np h
  obtain ⟨a,c,f⟩ := readers s (slots_value u) (uniform u)
  refine ⟨_,_,_,computes a.code,computes c.code,computes f.pack,fun x => ?_⟩
  rw [b x,from_check]
  exact result s (rows L x)

theorem lower (s : Spec) (b : Bool) {A : Language} (h : TM.NP A) :
    Counter.Karp A (storage s b) := by
  obtain ⟨_,w,_,_,v,_,g⟩ := transducers s h
  exact ⟨w,v,fun x => (g x).aligned b⟩

theorem binary_output {A : Language} (h : TM.NP A) :
    ∃ p w y, Counter.Computes p ∧ Counter.Computes w ∧ Counter.Computes y ∧
      ∀ x,Response Capsule.binary (A x) (p x) (w x) (y x) :=
  transducers _ h

end
end Twin.Relay

