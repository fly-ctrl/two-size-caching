import Twin.BinaryUnroll

namespace Twin.Binary
open Finset Poly
section

open Capsule Capsule.CNF Relay

def unwrap (s : Spec) (x : Data) :=
  match fastParse x with
  | some v => reduce s v
  | none => []

theorem readback (v : List ℕ) : fastParse (fastWrite v)=some v := by
  rw [same_write,decode_iff]
  exact ⟨(halves _).2.2,inverse v⟩

theorem equal_flatten (s : Spec) (x : Data) : unwrap s x=flatten s x := by
  rw [unwrap,flatten]
  split
  · next v h =>
    obtain ⟨a,b⟩ := (decode_iff _ _).mp h
    unfold shape at a
    rw [if_pos a,b]
  · next h =>
    have bad : ¬ shape x := by
      intro a
      have q := (decode_iff x (parse x)).mpr ⟨a,rfl⟩
      rw [h] at q
      contradiction
    unfold shape at bad
    rw [if_neg bad]

theorem checked (s : Spec) (m : Option Bool) (b : Bool) (x : Data) :
    standard s m b x ↔ language (target s m b) (unwrap s x) := by
  rw [equal_flatten,all_strings]

theorem ordered_write {v : ℕ} (s : Spec) (g : Source v) :
    Certificates s (∃ x,CNF.sat g x)
      (fastWrite (entries (exportPath s g))) (fastWrite (entries (exportCache s g)))
      (fastWrite (exportLP s g)) (fastWrite (Pledge.answer s g)) := by
  simp only [same_write]
  exact sorted s g

end
end Twin.Binary
