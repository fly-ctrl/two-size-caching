import Twin.RaysOffers

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d f in
theorem separate (a : volume L p=complete s U V) :
    number L (high r s.a s.b) p+minimum s r≤high r U V ∨ P := by
  let t := premium s r 1 s.b
  have j := pay_side d (show 0<1 by omega) s.b
  have b := (reg _ j).reject p f
  have v := loss reg d f 1 s.b
  rw [show E L s U V p=0 by simp [E,a],mul_zero,zero_add,one_mul,K] at v
  have m : gap t=minimum s r := by
    rw [gap,if_neg (sale j d).ne,(raised s r s.b (show 0<1 by omega)).2,mul_one]
    have u := Nat.le_mul_of_pos_left (s.b+1) s.ha
    have z := Nat.le_mul_of_pos_left (s.b+1) s.hb
    have := s.hab
    cases r <;> simp [minimum,low,t] <;> omega
  change L.value t p + gap t ≤ aim t U V ∨ P at b
  rw [m] at b
  have h := (natural reg d f).2
  exact b.imp_left (fun l => by unfold t at *;omega)

def limitCount (P : Prop) (s : Spec) (r : Bool) (U V D : ℕ) :=
  D≤high r U V ∧ (P ∨ D+minimum s r≤high r U V)

def picked (L : Line I) (s : Spec) (r : Bool) (U V D : ℕ) (p) :=
  volume L p=complete s U V ∧ D≤number L (high r s.a s.b) p

include reg d f in
theorem upper_face (D) (a : picked L s r U V D p) : limitCount P s r U V D :=
  ⟨a.2.trans (natural reg d f).2,
   (separate reg d f a.1).symm.imp_right (fun h => (Nat.add_le_add_right a.2 _).trans h)⟩

include reg d in
theorem lower_face (D) (a : limitCount P s r U V D) :
    ∃ p b,Physical L p C b ∧ picked L s r U V D p := by
  obtain ⟨_,_,w,u⟩ := witnesses reg d
  rcases a with ⟨v,h|h⟩
  · obtain ⟨p,b,q,y,z⟩ := u h
    exact ⟨_,_,q,by omega,by omega⟩
  obtain ⟨p,b,q,y,z⟩ := w
  exact ⟨_,_,q,by omega,by omega⟩

end Axis

end

end Twin.Rays
