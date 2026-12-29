import Twin.AmountCensus

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
open Classical

theorem values (h : sumFee s Z) (A : ℕ) {R : ℕ → Prop}
    (a : ∀ B,R B ↔ ∃ z,B+z=A ∧ rule s P Z z) (b : ∀ z,rule s P Z z → z≤A) :
    (counted R A).card=(below s Z).card+if P then 1 else 0 := by
  rw [← totalValues h (R:=rule s P Z) (P:=P) (fun _ => Iff.rfl)]
  have f (u) : u∈counted R A → u≤A ∧ A-u≤Z ∧ rule s P Z (A-u) := by
    intro m
    obtain ⟨z,e,k⟩ := (a u).mp (mem_filter.mp m).2
    rw [show A-u=z by omega]
    exact ⟨by omega,k.1.1,k⟩
  apply card_bij (fun u _ => A-u)
  · intro u m
    exact mem_filter.mpr ⟨mem_range.mpr (by have := f _ m;omega),(f _ m).2.2⟩
  · intro u g v t e
    have := f _ g
    have := f _ t
    omega
  intro v t
  have k := (mem_filter.mp t).2
  have := b v k
  exact ⟨A-v,mem_filter.mpr ⟨mem_range.mpr (by omega),
    (a _).mpr ⟨v,by omega,k⟩⟩,by omega⟩

namespace Exact
variable (e : Exact P s L C Z x)
include e

theorem amount_le (z) (a : rule s P Z z) : z≤2*L.allFees s := (e.bill a).1

theorem counts (b) :
    (counted (hitBill e.optimal.word.input s b C) (2*L.allFees s)).card=
        (below s Z).card+(if P then 1 else 0) ∧
    (counted (stayBill e.optimal.word.input s b C) (2*L.allFees s)).card=
        (below s Z).card+(if P then 1 else 0) :=
  ⟨values e.fee _ (fun B => (e.payments b B).1) e.amount_le,
   values e.fee _ (fun B => (e.payments b B).2.1) e.amount_le⟩

theorem saving : Z≤L.allFees s := by
  have g := e.optimal.upper.2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← g,profit]
  unfold allFees
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have b : 0<(L.size i:ℝ) := Nat.cast_pos.mpr (s.pos (e.optimal.word.sizes i))
  rw [div_le_iff₀ b,mul_comm (s.fee (L.size i):ℝ)]
  exact mul_le_mul_of_nonneg_right (e.optimal.upper.1.1.1 i).2 (Nat.cast_nonneg _)

theorem cache_top (b) :
    (e.optimal.word.input.CacheYes s b C (L.budget s Z) ↔ P) ∧
    (e.optimal.word.input.Static s b C (L.budget s Z) ↔ P) := by
  have h : e.optimal.word.input.CacheYes s b C (L.budget s Z) → P := by
    rintro ⟨y,r,t⟩
    obtain ⟨z,g,k⟩ := (e.payments b _).1.mp ⟨y,r,rfl⟩
    have := e.saving
    unfold Line.budget at t
    exact k.2 (by have := k.1.1;omega)
  have g : P → e.optimal.word.input.Static s b C (L.budget s Z) := by
    intro t
    obtain ⟨y,u,f,j⟩ := (e.bill ((apex e.fee _).mpr t)).2
    exact ⟨y,u,(f b).1,(f b).2,j.le⟩
  exact ⟨⟨h,fun t => Input.weak _ (g t)⟩,⟨fun t => h (Input.weak _ t),g⟩⟩
end Exact

end
end Twin.Amount

