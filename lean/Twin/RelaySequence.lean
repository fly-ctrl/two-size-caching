import Twin.RelayParts

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {s : Spec} {n : ℕ} {A : Block s (Cols n)}
    (σ : Bool) (a : Mist.Ink A (capacity s n) (Mist.middle s n) (Capsule.stop s n) .frozen)
    (es : List (Triple n)) (t : ℕ) (f : Price)

def costAt (s : Spec) {n} (σ : Bool) (t : ℕ) (f : Price) (e : Triple n) (j : ℕ) :=
  (sheet (Mist.three s σ e) (t+j*(3*days s))).total (later f (j*(3*per s n)))

theorem skip_step (e : Triple n) (j : ℕ) :
    costAt s σ t f e (j+1) =
      costAt s σ (t+3*days s) (later f (3*per s n)) e j := by
  unfold costAt
  rw [later_sum,Nat.succ_mul j (3*days s),Nat.succ_mul j (3*per s n)]
  rw [show t+(j*(3*days s)+3*days s)=t+3*days s+j*(3*days s) by omega,
    add_comm (j*(3*per s n))]

theorem split_first (e : Triple n) (es : List (Triple n))
    (g : Fin (e::es).length → ℕ) :
    ∑ i, g i=g 0 + ∑ i : Fin es.length, g i.succ :=
  Fin.sum_univ_succ (n:=es.length) g

theorem sum_steps :
    (sheet (Mist.through s σ a es) t).total f =
    (∑ i : Fin es.length,costAt s σ t f (es.get i) i.val)+
    (sheet a (t+es.length*(3*days s))).total (later f (es.length*(3*per s n))) := by
  induction es generalizing t f with
  | nil =>
    change (sheet a t).total f=_
    simp [later_zero]
  | cons e es ih =>
    let h := Mist.three s σ e
    let w := Mist.through s σ a es
    change ((sheet h t).join (sheet w (t+(clause s σ e).duration))).total f=_
    rw [Sheet.total_join]
    have b : (sheet h t).A.N.count=3*per s n := (three_shape s σ e).1 t
    rw [b,(three_shape s σ e).2]
    dsimp only [w,h]
    rw [ih]
    rw [split_first e es]
    simp only [List.get_cons_zero,Fin.val_zero,Fin.val_succ,
      skip_step,List.length_cons,later_sum,Nat.succ_mul es.length]
    have z (i : Triple n) : costAt s σ t f i 0=(sheet (Mist.three s σ i) t).total f := by
      simp [costAt,later_zero]
    rw [z,show t+(es.length*(3*days s)+3*days s)=t+3*days s+es.length*(3*days s) by omega,
      add_comm (es.length*(3*per s n)),← add_assoc]
    rfl

end
end Twin.Relay
