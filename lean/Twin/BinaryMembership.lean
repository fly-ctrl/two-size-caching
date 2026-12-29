import Twin.BinaryReindex

namespace Twin.Binary
open Finset Poly
section

open Counter
theorem closed {A B : Language} {p : Data → Data} (a : Bits tape p) (h : TM.NP B)
    (b : ∀ x,A x ↔ B (p x)) : TM.NP A := by
  obtain ⟨_,L,g,u⟩ := TM.local_np h
  exact local_to_tm ⟨_,transform p L,automatic a g,fun x => (b x).trans (u _)⟩

theorem old (s : Spec) (m : Option Bool) (b : Bool) :
    NPComplete (language (target s m b)) := by
  have a := Pledge.all_six s
  cases m with
  | none =>
    cases b
    · exact a.1
    exact a.2.1
  | some p =>
    cases b
    · exact a.2.2.1 p
    exact a.2.2.2.1 p

theorem member (s : Spec) (m : Option Bool) (b : Bool) :
    TM.NP (standard s m b) :=
  closed (fast_flatten s) (old s m b).1 (all_strings s m b)

def compress (x : Data) := write (unpack x)

theorem short_compress : Bits tape compress := printed raw.unpack

theorem exact_compress (F : File) : compress F.code=write (entries F) := by
  change write (unpack (pack (entries F))) = _
  rw [unpack_pack]

theorem lift_code (s : Spec) (m : Option Bool) (b : Bool) (F : File) :
    standard s m b (compress F.code) ↔ language (target s m b) F.code := by
  rw [exact_compress,roundtrip,language_code]

end
end Twin.Binary
