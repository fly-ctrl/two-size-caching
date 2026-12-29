import Twin.MistBlend

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Blend
open Capsule.Mix
variable {n : ℕ} {s : Spec} {M : Finset (Fin n)} {t C : ℕ} {V U F : Row n}

structure Freight (s : Spec) (M : Finset (Fin n)) (t : ℕ) (U V : Row n) : Prop where
  ship : Within (Mix.first s M t) U
  deliver : Within (Mix.last s M t) V

def plan (s : Spec) (M : Finset (Fin n)) (t) (U V : Row n) : Vector (net s M t) :=
  pair s M t (allot _ U) (allot _ V) s.a

variable (h : Freight s M t U V)
include h in
theorem Freight.screen : Screen (board s M t) (plan s M t U V) := by
  let R : Capsule.Board := ⟨back s n t,fun _ => true⟩
  have b : Screen R (fun _ => (s.a:ℝ)) :=
    ⟨fun _ => ⟨Nat.cast_nonneg _,le_rfl⟩,fun _ g => (g rfl).elim⟩
  exact (h.ship.screen.add h.deliver.screen).add b

include h in
theorem Freight.volume (u) : (net s M t).across (plan s M t U V) u =
    (↑((∑ i, if t≤u ∧ u<mid s M t i then U i else 0)+
       (∑ i, if mid s M t i≤u ∧ u<finish s t then V i else 0)+
       (if t≤u ∧ u<t+s.x then s.a else 0)):ℝ) := by
  rw [plan,across_pair,h.ship.level,h.deliver.level]
  simp only [Mix.first,Mix.last,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
  rfl

include h in
theorem Freight.starts {u} (l : t<u) (r) :
    incoming (net s M t) (plan s M t U V) u r=part s M t V u r := by
  rw [plan,incoming_pair,h.ship.starts,h.deliver.starts]
  simp [l.ne,Mix.first,Mix.last,part,Nat.succ_le_iff]

include h in
theorem Freight.stops {u} (l : u<finish s t) (r) :
    outgoing (net s M t) (plan s M t U V) u r=
      (↑(part s M t U u r + if t+s.x=u then s.a else 0):ℝ) := by
  rw [plan,outgoing_pair,h.ship.stops,h.deliver.stops]
  simp [l.ne',Mix.first,Mix.last,part,Nat.succ_le_iff]
end Blend

end
end Twin.Mist
