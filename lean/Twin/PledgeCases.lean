import Twin.PledgeReturn

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

theorem joined (s : Spec) {n} (M : Finset (Fin n)) (V F : Row n) (r : Fin n) (t) :
    page (merge s M V F r) t =
      ((recorded (Mix.first s M t) (V-F) V).join
        (recorded (Mix.last s M t) V V)).join (comeback s n t (Mix.slot s V r)) := by
  apply congrArg (Relay.SheetFor.mk (Mix.board s M t))
  funext i
  rcases i with (i|i)|i <;> rfl

variable {L : ∀ x,Finset (Fin (n x))} {W V : ∀ x,Row (n x)} {i : ∀ x,Fin (n x)}

theorem combine (s : Spec) (b : Easy R n) (m : Marked R L) (u : Values R W)
    (v : Values R V) (e : Easy R (fun x => (i x).val)) (k : Easy R t) :
    Entries R (fun x => merge s (L x) (V x) (W x) (i x)) t := by
  have y : Values R (fun x => V x-W x) :=
    fun {_ _ _} h i z => (v h i z).sub (u h i z)
  unfold Entries
  simp only [joined]
  exact ((begin_roll (s:=s) b m y v k).join
    (end_roll (s:=s) b m v v k)).join (returns s b k v e)

theorem basic (s : Spec) (c z : Bool) (b : Easy R n) (v : Values R V) (k : Easy R t) :
    Entries R (fun x => layer s c z (wide _) (V x)) t :=
  plain s c z b (fun {_ _ _} _ _ _ => num _ 2) v k

theorem clean_once (s : Spec) (z : Bool) (a : Easy R n) (v : Values R V) (k : Easy R t) :
    Entries R (fun x => purge s z (V x)) t :=
  (basic s true z a v k).next (basic s false false a v
    (k.add (num _ (s.time (each s true)))))

theorem washed (s : Spec) (z : Bool) (a : Easy R n) (v : Values R V) (k : Easy R t) (d) :
    Entries R (fun x => clear s z (V x) d) t := by
  induction d with
  | zero => exact clean_once s z a v k
  | succ d ih =>
    have y : Easy R (fun x => t x+(wash s (n x) z d).duration) :=
      (k.add (num _ ((d+1)*(s.x+s.y)))).congr fun _ => by rw [(shape_wash ..).2]
    exact ih.next (clean_once s false a v y)

end
end Twin.Pledge

