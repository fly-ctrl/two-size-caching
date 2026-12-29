import Twin.TallyPart

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

def series (k : Seam.Kit s) : List (Item v c) → Sheet
  | [] => blank s
  | g :: l => (single k g).join (series k l)

theorem all (u : universal k) (G : List (Item v c)) :
    Stock (series k G) s (cap k v c) (no G) := by
  induction G with
  | nil => exact empty_stock (enough k v c)
  | cons g l ih =>
    rw [series,no]
    split
    · rename_i h
      exact attach_yes (single_meets u g) h ih
    rename_i h
    exact attach_no (single_meets u g) (single_room k g) h ih

theorem bounded (u : universal k) (G : List (Item v c)) :
    (series k G).count≤G.length*limit k v c ∧
    (series k G).price≤G.length*limit k v c := by
  induction G with
  | nil =>
    change Fintype.card (Fin 0)≤_ ∧ 0≤_
    exact ⟨by rw [Fintype.card_fin];omega,Nat.zero_le _⟩
  | cons g l ih =>
    rw [series,List.length_cons,Nat.succ_mul,Sheet.width]
    have h := single_bound u g
    exact ⟨by omega,show (single k g).price+(series k l).price≤_ by omega⟩

def packet (k : Seam.Kit s) (G : List (Item v c)) := series k (extra s G)
def budget (k : Seam.Kit s) (G : List (Item v c)) :=
  mark s (packet k G).price (extra s G).length

def small (k : Seam.Kit s) (G : List (Item v c)) :=
  smallCount s (packet k G).price (budget k G)
def largeCopies (k : Seam.Kit s) (G : List (Item v c)) :=
  largeCount s (packet k G).price (budget k G)
def print (k : Seam.Kit s) (G : List (Item v c)) :=
  (packet k G).last s (small k G) (largeCopies k G)

theorem instance_shape (u : universal k) (G : List (Item v c)) :
    Tail s (packet k G).price (small k G) (largeCopies k G) ∧
    (print k G).price=budget k G ∧ small k G + largeCopies k G≤budget k G :=
  choice (all u (extra s G)).fee (highMark s (packet k G).price (extra s G).length)

def width (k : Seam.Kit s) (G : List (Item v c)) :=
  (print k G).whole s (no (extra s G))

theorem reach (u : universal k) (G : List (Item v c)) :
    Money (print k G) s (cap k v c) (width k G) :=
  last_money (all u (extra s G)) (enough k v c)
    (by rw [(counts s G).2.1]; omega) (instance_shape u G).1

end
end Twin.Tally

