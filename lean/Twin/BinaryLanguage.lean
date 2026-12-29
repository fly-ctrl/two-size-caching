import Twin.BinaryRecovery

namespace Twin.Binary
open Finset Poly
section

variable {D D' : Type} {R : D → Env} {S : D' → Env}

instance (x : Data) : Decidable (shape x) := by unfold shape;infer_instance

def standard (s : Spec) (m : Option Bool) (b : Bool) : Language :=
  fun x => shape x ∧ language (target s m b) (expand x)

def flatten (s : Spec) (x : Data) : Data :=
  if x.length%2=0 ∧ pack (unpack (left x))=left x then reduce s (parse x) else []

theorem roundtrip (s : Spec) (m : Option Bool) (b : Bool) (F : File) :
    standard s m b (write (entries F)) ↔ target s m b F := by
  rw [standard,expand,inverse,and_iff_right (halves (entries F)).2.2]
  exact language_code _ _

theorem all_strings (s : Spec) (m : Option Bool) (b : Bool) (x : Data) :
    standard s m b x ↔ language (target s m b) (flatten s x) := by
  rw [standard,expand,flatten]
  split
  · next h => rw [reduced,and_iff_right (show shape x from h)]
  · next h =>
    have z : ¬ language (target s m b) [] := by
      intro a
      have e := (recode [] _).mp a
      obtain ⟨F,c,_⟩ := e
      cases c
    simp [shape,h,z]

theorem measured {v : D → Data} (a : Bits R v) :
    Easy R (fun x => (parse (v x)).length) :=
  (first a).unpack.len.congr fun _ => by simp [parse,numbers]

theorem fast_flatten (s : Spec) : Bits tape (flatten s) := by
  have e := measured raw
  have t := (e.mul (num _ (s.L+s.ca+s.cb+1))).add (num _ s.b)
  have k := (small raw t.succ).pack
  have r := valid_shape raw
  refine ⟨(r.ite k.len (num _ 0)).congr fun x => ?_,?_⟩
  · rw [flatten]
    change (if shape x then (reduce s (parse x)).length else 0)=_
    rw [apply_ite List.length]
    rfl
  intro T V p h i u
  apply ((r.pull h).and (k.get h u)).congr
  intro x
  change shape (p x) ∧ flag (reduce s (parse (p x))) (i x) ↔ _
  rw [flatten]
  unfold shape
  split
  · next a => simp [a]
  · next a => simp [a,flag]

end
end Twin.Binary
