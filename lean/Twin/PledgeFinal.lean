import Twin.PledgeDecide

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay Capsule.CNF Counter
variable {v : ℕ}

def Outputs (s : Spec) (A : Prop) (p w y t : Data) :=
  Response s A p w y ∧ (A ↔ rooms s p) ∧
    realized s (decode p) (decode w) (unpack t) ∧ pack (unpack t)=t

theorem supplied (s : Spec) (g : Source v) :
    Outputs s (∃ x,CNF.sat g x) (pathFile s g).code (cacheFile s g).code
      (pack (loadFile s g)) (pack (answer s g)) := by
  refine ⟨Relay.result s g,rooms_iff s g,?_,?_⟩
  · rw [decode_code,decode_code,unpack_pack]
    exact exact_loss s g
  rw [unpack_pack]

theorem executable (s : Spec) (g : Source v) :
    Outputs s (∃ x,CNF.sat g x) (exportPath s g).code (exportCache s g).code
      (pack (exportLP s g)) (pack (answer s g)) := by
  rw [export_lp,export_path,export_cache]
  exact supplied s g

theorem four (s : Spec) {A : Language} (h : TM.NP A) :
    ∃ p w y t,Computes p ∧ Computes w ∧ Computes y ∧ Computes t ∧
      ∀ x,Outputs s (A x) (p x) (w x) (y x) (t x) := by
  obtain ⟨r,L,u,b⟩ := TM.local_np h
  have v := Relay.uniform u
  have k := slots_value u
  obtain ⟨a,c,f⟩ := readers s k v
  have l := Pledge.uniform s k v
  refine ⟨_,_,_,_,computes a.code,computes c.code,computes f.pack,computes l.pack,fun x => ?_⟩
  rw [b x,from_check]
  exact supplied s (rows L x)

theorem rooms_complete (s : Spec) : NPComplete (rooms s) := by
  refine ⟨member s,fun A h => ?_⟩
  obtain ⟨p,_,_,_,u,_,_,_,g⟩ := four s h
  exact ⟨p,u,fun x => (g x).2.1⟩

def six (s : Spec) :=
  NPComplete (flow s) ∧ NPComplete (rooms s) ∧ (∀ b,NPComplete (caching s b)) ∧
    (∀ b,NPComplete (storage s b)) ∧
    ∀ A,TM.NP A → ∃ p w y t,Computes p ∧ Computes w ∧ Computes y ∧ Computes t ∧
      ∀ x,Outputs s (A x) (p x) (w x) (y x) (t x)

theorem all_six (s : Spec) : six s :=
  ⟨(together s).1,rooms_complete s,(together s).2.1,Relay.complete s,fun _ => four s⟩

theorem one_two (u v : ℕ) (hu : 0<u) (hv : 0<v) : six (Reduction.oneTwo u v hu hv) :=
  all_six _

theorem unit12 : six Capsule.binary := all_six _

end
end Twin.Pledge

