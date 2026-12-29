import Twin.CollarCheap

namespace Twin.Collar
open Finset Direct

namespace Small
open Poly Binary
variable (s : Spec) (C : ℕ)

def regularBinary (s : Spec) (C : ℕ) : Language :=
  fun x => shape x ∧ language (slice s C) (Binary.expand x)

theorem head_bound (F : File) : 2*s.a < Binary.limit s (total F) := by
  have h := s.a_le
  have r : 2≤total F := by simp [total,entries]
  have b := Nat.mul_le_mul r (show s.a≤s.L+s.ca+s.cb+1 by omega)
  unfold Binary.limit
  omega

theorem capped_code {F : File} (y : Relay.placed s true F) {x : Data}
    (a : shape x) (e : parse x=entries F) :
    flatten s x=(lowerFile F (Binary.limit s (total F))).code := by
  unfold shape at a
  rw [flatten,if_pos a,e,Binary.reduce]
  exact congrArg pack (shortened (m:=some true) (b:=true) y).1

def correctHead (C : ℕ) (x : Data) :=
  cell (restrict (C+1) (parse x)) 0=C

theorem correct (h : C<2*s.a) (x : Data) :
    regularBinary s C x ↔ correctHead C x ∧ language (slice s C) (flatten s x) := by
  constructor
  · rintro ⟨a,u⟩
    obtain ⟨F,e,l,g⟩ := (recode _ _).mp u
    have p := capped_code s g a e
    have t : target s (some true) true F := g
    refine ⟨?_,?_⟩
    · rw [correctHead,e]
      change min (C+1) F.C=C
      omega
    rw [p,language_code]
    exact ⟨(min_eq_right (l ▸ (h.trans (head_bound s F)).le)).trans l,(shortened t).2⟩
  rintro ⟨b,y⟩
  have z : language (target s (some true) true) (flatten s x) :=
    ⟨y.1,y.2.2⟩
  obtain ⟨a,t⟩ := (all_strings _ _ _ _).mpr z
  obtain ⟨F,e,g⟩ := (recode _ _).mp t
  rw [correctHead,e] at b
  change min (C+1) F.C=C at b
  exact ⟨a,(recode _ _).mpr ⟨F,e,by omega,g⟩⟩
end Small

end Twin.Collar
