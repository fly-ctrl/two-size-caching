import Twin.TallyHoles

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

open Classical

def totalFees (a : Sheet) (s : Spec) := 2*a.line.allFees s

variable {R : ℕ → Prop}

theorem same (h : ∀ z,R z ↔ priceSet s W z) (g : ∀ z,priceSet s W z → z≤Z) :
    Amount.counted R Z=Amount.counted (priceSet s W) W := by
  apply Finset.ext
  intro z
  rw [Amount.counted,Amount.counted,mem_filter,mem_filter,mem_range,mem_range,Nat.lt_succ_iff,
    Nat.lt_succ_iff,h]
  exact ⟨fun j => ⟨j.2.1,j.2⟩,fun j => ⟨g _ j.2,j.2⟩⟩

theorem complement (h : ∀ B,R B ↔ ∃ z,B+z=Z ∧ priceSet s W z)
    (g : ∀ z,priceSet s W z → z≤Z) :
    (Amount.counted R Z).card=(Amount.counted (priceSet s W) W).card := by
  have f (u) : u∈Amount.counted R Z → u≤Z ∧ Z-u≤W ∧ priceSet s W (Z-u) := by
    intro m
    obtain ⟨z,e,k⟩ := (h u).mp (mem_filter.mp m).2
    rw [show Z-u=z by omega]
    exact ⟨by omega,k.1,k⟩
  apply card_bij (fun u _ => Z-u)
  · intro u m
    exact mem_filter.mpr ⟨mem_range.mpr (by have := f _ m;omega),(f _ m).2.2⟩
  · intro u j v t e
    have := f _ j
    have := f _ t
    omega
  intro v t
  have k := (mem_filter.mp t).2
  have := g v k
  exact ⟨Z-v,mem_filter.mpr ⟨mem_range.mpr (by omega),
    (h _).mpr ⟨v,by omega,k⟩⟩,by omega⟩

def reports (a : Sheet) (s : Spec) (C N : ℕ) (w : a.line.Word s) :=
  let F := totalFees a s
  (Amount.counted (found a.line s C) F).card=N ∧
  (Amount.counted (stable a.line s C) F).card=N ∧
  ∀ f,(Amount.counted (hitBill w.input s f C) F).card=N ∧
      (Amount.counted (stayBill w.input s f C) F).card=N

theorem Money.counts (e : Money a s C W) {N}
    (h : N+missing s=W/Gap.unitFee s+1) :
    reports a s C N e.cert.word := by
  have f (z) (g : priceSet s W z) : z≤totalFees a s := (e.execution g).1
  have g : (Amount.counted (priceSet s W) W).card=N :=
    Nat.add_right_cancel ((size e.lattice e.room).trans h.symm)
  exact ⟨(congrArg Finset.card (same (fun z => (e.amounts z).1) f)).trans g,
    (congrArg Finset.card (same (fun z => (e.amounts z).2.1) f)).trans g,
    fun b => ⟨(complement (fun B => (e.payments b B).1) f).trans g,
      (complement (fun B => (e.payments b B).2.1) f).trans g⟩⟩

end
end Twin.Tally

