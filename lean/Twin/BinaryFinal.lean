import Twin.BinaryResponse

namespace Twin.Binary
open Finset Poly
section

open Counter Capsule.CNF Relay
variable {D D' : Type} {R : D → Env} {S : D' → Env}

theorem list_term {F : D → File} (a : Reader R F) :
    Flat R (fun x => entries (F x)) :=
  a.cap.cons (a.bound.cons (a.n.cons (a.wire.sizes.app a.wire.trace)))

theorem four (s : Spec) {A : Language} (h : TM.NP A) :
    ∃ p w y t,Computes p ∧ Computes w ∧ Computes y ∧ Computes t ∧
      ∀ x,Certificates s (A x) (p x) (w x) (y x) (t x) := by
  obtain ⟨r,L,u,b⟩ := TM.local_np h
  have v := Relay.uniform u
  have k := slots_value u
  obtain ⟨a,c,f⟩ := readers s k v
  have l := Pledge.uniform s k v
  refine ⟨_,_,_,_,computes (printed (list_term a)),computes (printed (list_term c)),
    computes (printed f),computes (printed l),fun x => ?_⟩
  rw [b x,from_check]
  exact solve s (rows L x)

theorem complete (s : Spec) (m : Option Bool) (b : Bool) :
    NPComplete (standard s m b) := by
  refine ⟨member _ _ _,fun _ h => ?_⟩
  obtain ⟨p,w,y,t,a,c,_,_,v⟩ := four s h
  refine ⟨fun x => select (p x) (w x) m,?_,fun x => criterion (v x) m b⟩
  cases m
  · exact a
  exact c

def six (s : Spec) :=
  (∀ m b,NPComplete (standard s m b)) ∧
    ∀ A,TM.NP A → ∃ p w y t,Computes p ∧ Computes w ∧ Computes y ∧ Computes t ∧
      ∀ x,Certificates s (A x) (p x) (w x) (y x) (t x)

theorem all_six (s : Spec) : six s := ⟨complete s,fun _ => four s⟩

theorem one_two (u v : ℕ) (hu : 0<u) (hv : 0<v) : six (Reduction.oneTwo u v hu hv) :=
  all_six _

theorem fault12 : six (Reduction.oneTwo 1 1 (by decide) (by decide)) := all_six _
theorem bit12 : six (Reduction.oneTwo 1 2 (by decide) (by decide)) := all_six _

theorem unary_binary (s : Spec) : Pledge.six s ∧ six s :=
  ⟨Pledge.all_six s,all_six s⟩

end
end Twin.Binary
