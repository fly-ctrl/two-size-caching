import Twin.TallyBound

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

theorem census (u : universal k) (G : List (Item v c)) :
    let a := print k G
    let n := rank s (packet k G).price (yes G)
    let w := (reach u G).cert.word
    let C := cap k v c
    let W := width k G
    let m := G.length+s.ca*s.cb
    let b := m*limit k v c+quota k v c m
    w.input.Twice s ∧ w.input.len≤2*b ∧ a.price≤b ∧
    a.line.opt s (a.line.LP C) a.price a.units ∧
    a.line.opt s (a.line.forcedLP C) a.price a.units ∧
    (∀ z,(found a.line s C z ↔ priceSet s W z) ∧
          (stable a.line s C z ↔ priceSet s W z) ∧ (holds a.line s C z ↔ priceSet s W z)) ∧
    (∀ f B,(hitBill w.input s f C B ↔ payment a s W B) ∧
           (stayBill w.input s f C B ↔ payment a s W B) ∧
           (Seam.Outcome.realizes w C B ↔ payment a s W B)) ∧
    reports a s C n w ∧
    n/slope s-base s (packet k G).price=yes G ∧
    ∀ i,digit s i → n.testBit i=decide (yes G%2=1) := by
  have p := print_bound u G
  have b := reach u G
  have z := b.cert
  exact ⟨z.word.input_twice,(Nat.mul_le_mul_right 2 p.2).trans (mul_comm ..).le,
    p.1.trans (Nat.le_add_left ..),z.upper,Mist.vertex_under z.word z.valid z.upper,
    b.amounts,b.payments,b.counts (formula u G),recover ..,fun _ h => bit h ..⟩

theorem fixed (s : Spec) :
    ∃ (k : Seam.Kit s) (i : ℕ),universal k ∧ digit s i ∧
      ∀ {v c} (G : List (Item v c)),
        let a := print k G
        ∃ (w : a.line.Word s) (n : ℕ),reports a s (cap k v c) n w ∧
          n/slope s-base s (packet k G).price=yes G ∧
          n.testBit i=decide (yes G%2=1) := by
  obtain ⟨k,h⟩ := constant s
  obtain ⟨i,e⟩ := index s
  refine ⟨k,i,h,e,?_⟩
  intro v c G
  obtain ⟨_,_,_,_,_,_,_,a,b,d⟩ := census h G
  exact ⟨_,_,a,b,d _ e⟩

end
end Twin.Tally

