import Twin.TallySeries

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

theorem formula (u : universal k) (G : List (Item v c)) :
    rank s (packet k G).price (yes G)+missing s=width k G/Gap.unitFee s+1 := by
  apply decode (n:=(extra s G).length) (r:=no (extra s G))
  · have d := (all u (extra s G)).budget
    have t := (instance_shape u G).2.1
    have h : (packet k G).price≤(print k G).price := Nat.le_add_right ..
    unfold width Sheet.whole
    rw [Nat.sub_add_cancel (d.trans h)]
    exact t
  rw [← (counts s G).1]
  exact population _

def quota (k : Seam.Kit s) (v c m) :=
  mark s (m*limit k v c) m

theorem print_bound (u : universal k) (G : List (Item v c)) :
    let m := G.length+s.ca*s.cb
    (print k G).price≤quota k v c m ∧
    (print k G).count≤m*limit k v c+quota k v c m := by
  have p := bounded u (extra s G)
  rw [(counts s G).2.2] at p
  have m : budget k G≤quota k v c (G.length+s.ca*s.cb) := by
    unfold budget quota mark
    rw [(counts s G).2.2]
    refine Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) _) _)
    unfold base packet
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right p.2 _) _)
  refine ⟨(instance_shape u G).2.1.le.trans m,?_⟩
  rw [print,Sheet.last,Sheet.width]
  have t : (suffix s (small k G) (largeCopies k G)).count=small k G+largeCopies k G :=
    Fintype.card_sum.trans (by rw [Fintype.card_fin,Fintype.card_fin])
  rw [t]
  exact Nat.add_le_add p.1 ((instance_shape u G).2.2.trans m)

end
end Twin.Tally
