import Twin.RaysThree

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

theorem volume_eq (h : L.Word s) (p) :
    volume L p=complete s (number L s.a p) (number L s.b p) := by
  have e := equal h (L.units p)
  rw [sizeCash,numCash h,numCash h] at e
  unfold complete
  exact_mod_cast e

theorem value_eq (h : L.Word s) (p) :
    L.value s p=aim s (number L s.a p) (number L s.b p) := by
  have e := coins h (L.units p)
  rw [h.binary_profit,numCash h,numCash h] at e
  unfold aim
  exact_mod_cast e

def totals (L : Line I) (s : Spec) (U V j k l m : ℕ) (p : I → Bool) :=
  number L s.a p+j=U+l ∧ number L s.b p+k=V+m

def offer (L : Line I) (s : Spec) (C U V j k l m : ℕ) :=
  ∃ p a,Physical L p C a ∧ totals L s U V j k l m p

theorem recover (h : L.Word s) {j k l m a b : ℕ}
    (w : witness L s r C U V a b) (c : complete s j k=complete s l m+a)
    (g : high r j k=high r l m+b) : offer L s C U V j k l m := by
  obtain ⟨p,d,q,v,y⟩ := w
  refine ⟨p,d,q,?_⟩
  rw [volume_eq h] at v
  have z : complete s (number L s.a p+j) (number L s.b p+k) =
      complete s (U+l) (V+m) := by
    have e : ∀ i j k l,complete s (i+k) (j+l)=complete s i j+complete s k l := by
      intros;unfold complete;ring
    rw [e,e,c,← v]
    omega
  rw [totals]
  unfold complete at z
  cases r <;> simp only [high,Bool.false_eq_true,↓reduceIte] at y g
  · have e : number L s.b p+k=V+m := by omega
    rw [e] at z
    exact ⟨Nat.eq_of_mul_eq_mul_right s.ha (Nat.add_right_cancel z),e⟩
  have e : number L s.a p+j=U+l := by omega
  rw [e] at z
  exact ⟨e,Nat.eq_of_mul_eq_mul_right s.hb (Nat.add_left_cancel z)⟩

end Axis

end

end Twin.Rays
