import Twin.RaysCircuits

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

theorem filtered {I J : Type} [Fintype I] [Fintype J] (f : I ≃ J)
    {p : I → Prop} {q : J → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i,p i ↔ q (f i)) :
    (univ.filter p).card=(univ.filter q).card := by
  calc
    _ = ∑ i : I,if p i then (1:ℕ) else 0 := by rw [← sum_filter];simp
    _ = ∑ j : J,if q j then (1:ℕ) else 0 := by
      rw [← Equiv.sum_comp f]
      exact sum_congr rfl (fun i _ => if_congr (h i) rfl rfl)
    _ = _ := by rw [← sum_filter];simp

theorem rank {I J : Type} [Fintype I] [Fintype J] (f : I ≃ J)
    {c : Number I} {d : Number J} (e : ∀ i,c.code i=d.code (f i))
    {p : I → ℕ} {q : J → ℕ} (h : ∀ i j,p i≤p j ↔ q (f i)≤q (f j)) (i) :
    Rank.pos p c i=Rank.pos q d (f i) := by
  apply filtered f
  intro j
  have a := h i j
  have b := h j i
  rcases lt_trichotomy (p i) (p j) with u|u|u
  · exact iff_of_false (Rank.lift p c u).not_gt
      (Rank.lift q d (show q (f i)<q (f j) by omega)).not_gt
  · have g : q (f i)=q (f j) := by omega
    unfold Rank.key
    simp only [u,g,e,add_lt_add_iff_left]
  exact iff_of_true (Rank.lift p c u)
    (Rank.lift q d (show q (f j)<q (f i) by omega))

end Axis

end

end Twin.Rays
