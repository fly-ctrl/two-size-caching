import Twin.TallyData

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

def cap (k : Seam.Kit s) (v c) := capacity s (2*(v+1+k.n+1+(c+2)))
def limit (k : Seam.Kit s) (v c) := Output.factor k*(v+1+1+(c+2)+k.n)^2

def single (k : Seam.Kit s) (g : Item v c) : Sheet :=
  let Z := Output.target k g.val
  ⟨Output.Id k g.val Z,inferInstance,Output.word k g.val Z,Z,
    fun i => (Output.vector k g.val Z i:ℝ)⟩

theorem cap_eq (k : Seam.Kit s) (g : Item v c) : k.cap g.val=cap k v c := by
  simp only [Seam.Kit.cap,Seam.Kit.size,CNF.mass,Seam.Key.pad,List.length_map,g.property,cap]

theorem enough (k : Seam.Kit s) (v c) : s.b≤cap k v c :=
  s.b_le.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem single_meets (u : universal k) (g : Item v c) :
    Exact (accepts g) s (single k g).line (cap k v c) (single k g).price (single k g).units := by
  rw [← cap_eq k g]
  exact Output.displayed u g.val

theorem single_room (k : Seam.Kit s) (g : Item v c) :
    4*(s.ca*s.cb)≤(single k g).price := by
  have h := (tuned (Output.limit k g.val) s).2
  change _≤tune s (Output.ceiling k g.val)
  have e : s.cb*(2*s.ca)=2*(s.ca*s.cb) := by ring
  omega

theorem single_bound (u : universal k) (g : Item v c) :
    (single k g).count≤limit k v c ∧ (single k g).price≤limit k v c := by
  have h := Output.bounded u g.val
  simp only [CNF.mass,g.property] at h
  exact ⟨h.1,h.2.1⟩

end
end Twin.Tally

