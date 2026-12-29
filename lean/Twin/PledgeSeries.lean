import Twin.PledgeRates

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {s : Spec} {n : ℕ} {A : Block s (Cols n)} (σ : Bool)
    (a : Plan A) (es : List (Triple n)) (t : ℕ) (f : Price)
def subtotal (s : Spec) {n} (σ : Bool) (t : ℕ) (f : Price) (e : Triple n) (j : ℕ) :=
  (page (Pledge.check s σ (initial n) e) (t+j*(3*days s))).total (later f (j*(3*per s n)))

theorem skip_step (e : Triple n) (j : ℕ) :
    subtotal s σ t f e (j+1) =
      subtotal s σ (t+3*days s) (later f (3*per s n)) e j := by
  unfold subtotal
  rw [later_sum,Nat.succ_mul j (3*days s),Nat.succ_mul j (3*per s n)]
  rw [show t+(j*(3*days s)+3*days s)=t+3*days s+j*(3*days s) by omega,
    add_comm (j*(3*per s n))]

theorem sum_steps :
    (page (run (initial n) a σ es) t).total f =
    (∑ i : Fin es.length,subtotal s σ t f (es.get i) i.val)+
    (page a (t+es.length*(3*days s))).total (later f (es.length*(3*per s n))) := by
  induction es generalizing t f with
  | nil =>
    change (page a t).total f=_
    simp [later_zero]
  | cons e es ih =>
    let h := Pledge.check s σ (initial n) e
    let w := run (initial n) a σ es
    change (page (seq h w) t).total f=_
    rw [page_join]
    rw [Sheet.total_join]
    have b : (page h t).A.N.count=3*per s n := (three_shape s σ e).1 t
    rw [b,(three_shape s σ e).2]
    dsimp only [w,h]
    rw [ih]
    rw [split_first e es]
    simp only [List.get_cons_zero,Fin.val_zero,Fin.val_succ,
      skip_step,List.length_cons,later_sum,Nat.succ_mul es.length]
    have z (i : Triple n) : subtotal s σ t f i 0=(page (Pledge.check s σ (initial n) i) t).total f := by
      simp [subtotal,later_zero]
    rw [z,show t+(es.length*(3*days s)+3*days s)=t+3*days s+es.length*(3*days s) by omega,
      add_comm (es.length*(3*per s n)),← add_assoc]
    rfl

end
end Twin.Pledge

