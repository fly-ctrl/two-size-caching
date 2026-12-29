import Twin.TallyTable

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

def holeCost (s : Spec) :=
  let Q := lane s (s.ca*s.cb)
  let D := table s (s.ca*s.cb)
  (Q.filter (fun j : ℕ => Gap.testCoin s.ca s.cb j ≠ true)).card+
    (Q.filter (fun j => j∉D)).card

def rate (s : Spec) := Gap.smallest s/Gap.unitFee s
def measure (s : Spec) (V n : ℕ) :=
  Gap.unitFee s*((base s V+n)*rate s+holeCost s-1)
def formulaCount (s : Spec) (V q : ℕ) := (base s V+q)*rate s
def read (s : Spec) (V N : ℕ) := N/rate s-base s V

theorem holes (s : Spec) : holeCost s=missing s := by
  classical
  unfold holeCost missing failures
  dsimp only
  congr 2
  · apply Finset.filter_congr
    intro z _
    rw [Ne,Gap.testCoin_spec _ s.hca s.hcb,is_coin]
  apply Finset.filter_congr
  intro z g
  have e := (mem_range.mp (mem_filter.mp g).1).le
  exact not_congr ((table_iff ..).trans (and_iff_right e))

theorem prices (s : Spec) (V n) : measure s V n=mark s V n := by
  rw [measure,rate,Gap.smallest_eq,holes]
  rfl

theorem counted_eq (s : Spec) (V q) : formulaCount s V q=rank s V q := by
  rw [formulaCount,rate,Gap.smallest_eq]
  rfl

theorem correct (u : universal k) (G : List (Item v c)) :
    let V := (packet k G).price
    let n := formulaCount s V (yes G)
    let a := print k G
    a.price=measure s V (G.length+s.ca*s.cb) ∧
    reports a s (cap k v c) n (reach u G).cert.word ∧
    read s V n=yes G ∧
    ∀ i,digit s i → n.testBit i=decide (yes G%2=1) := by
  dsimp only
  rw [counted_eq,prices,← (counts s G).2.2]
  obtain ⟨_,_,_,_,_,_,_,a,b,d⟩ := census u G
  refine ⟨(instance_shape u G).2.1,a,?_,d⟩
  rw [read,rate,Gap.smallest_eq]
  exact b

end
end Twin.Tally
