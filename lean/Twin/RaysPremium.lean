import Twin.RaysEnvelope

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

def high (r : Bool) (A B : ℕ) := if r then A else B
def low (r : Bool) (A B : ℕ) := if r then B else A

def premium (s : Spec) (r : Bool) (k m : ℕ) : Spec :=
  ⟨s.a,s.b,s.a*(m+1)+(if r then k else 0),s.b*(m+1)+(if r then 0 else k),s.ha,s.hab,
   Nat.add_pos_left (Nat.mul_pos s.ha (Nat.succ_pos _)) _,
   Nat.add_pos_left (Nat.mul_pos s.hb (Nat.succ_pos _)) _⟩

@[simp] theorem rateA (s : Spec) (r k m) : (premium s r k m).a=s.a := rfl
@[simp] theorem rateB (s : Spec) (r k m) : (premium s r k m).b=s.b := rfl
@[simp] theorem rateSmall (s : Spec) (r k m) :
    (premium s r k m).ca=s.a*(m+1)+(if r then k else 0) := rfl
@[simp] theorem rateLarge (s : Spec) (r k m) :
    (premium s r k m).cb=s.b*(m+1)+(if r then 0 else k) := rfl

def pays (s : Spec) (r : Bool) : Prop := if r then s.y<s.x else s.x<s.y
def minimum (s : Spec) (r : Bool) := low r s.a s.b
def wage (s : Spec) (r : Bool) := low r s.ca s.cb

theorem high_positive (a b) (u : 0<a) (v : 0<b) (r) : 0<high r a b := by cases r <;> assumption
theorem low_positive (a b) (u : 0<a) (v : 0<b) (r) : 0<low r a b := by cases r <;> assumption

theorem pays.ne (d : pays s r) : s.x≠s.y := by
  cases r <;> simp only [pays,Bool.false_eq_true,↓reduceIte] at d <;> omega

theorem pays.amount (d : pays s r) :
    change s + high r s.a s.b*wage s r=minimum s r*high r s.ca s.cb := by
  cases r <;> simp [pays,change,Spec.x,Spec.y,wage,minimum,high,low] at * <;> omega

theorem fee (s : Spec) (r : Bool) (k m) :
    (premium s r k m).x=(premium s r k m).y + s.b*k ∧ r=true ∨
    (premium s r k m).y=(premium s r k m).x + s.a*k ∧ r=false := by
  cases r
  · right
    simp [Spec.x,Spec.y]
    ring
  left
  simp [Spec.x,Spec.y]
  ring

theorem raised (s : Spec) (r : Bool) (m) {k} (u : 0<k) :
    pays (premium s r k m) r ∧ change (premium s r k m)=minimum s r*k := by
  have q := Nat.mul_pos s.ha u
  have g := Nat.mul_pos s.hb u
  rcases fee s r k m with ⟨l,rfl⟩|⟨l,rfl⟩ <;>
    simp only [pays,Bool.false_eq_true,↓reduceIte,change,minimum,low] <;> omega

theorem pay_side (a : pays s r) {k} (b : 0<k) (m) : Alike s (premium s r k m) := by
  have d := (raised s r m b).1
  refine ⟨rfl,rfl,?_,?_⟩ <;> cases r <;> simp [pays] at a d <;> omega

end Axis

end

end Twin.Rays
