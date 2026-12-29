import Twin.SwapFit

namespace Twin

theorem Bundle.full_gain {n : ℕ} (B : Bundle n) (s : Spec) (S : Finset (Fin n)) :
    B.net.gain s (B.take S) = ∑ v ∈ S, s.fee (B.task v).d * B.num v := by
  rw [Net.gain, B.eval_net,← Finset.univ_inter S,← Finset.sum_ite_mem]
  rw [Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i ∈ S <;> simp [Bundle.chosen,Bundle.take,e]

namespace Gate.Switch
open Row Net
variable {n : ℕ} {M T : Finset (Fin n)} {l h : Fin n} (q : Switch M T l h) (s : Spec) (t : ℕ)
include q

theorem new_gain :
    (last s M t).net.gain s (later s M T l t) =
      (last s M t).net.gain s ((last s M t).take T) + s.extra := by
  rw [Bundle.full_gain,Net.gain,Bundle.eval_net]
  simp only [q.later_num, Nat.mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.univ_inter T,← Finset.sum_ite_mem,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  · rw [Finset.sum_eq_single l]
    · by_cases g : s.x ≤ s.y <;> simp [Spec.extra,last,q.low,g]
    · intro j _ ne
      simp [ne]
    · simp

theorem old_gain :
    (last s M t).net.gain s ((last s M t).take (insert h T)) =
      (last s M t).net.gain s ((last s M t).take T) + s.h*s.cb := by
  rw [Bundle.full_gain,Bundle.full_gain,Finset.sum_insert q.out,add_comm]
  simp [last,q.high,mul_comm]

theorem price :
    (net s M t).gain s (pick s M T l h t) + s.gap =
      (net s M t).gain s (take s M t (insert h T)) := by
  have g (p : (net s M t).Pick) : (net s M t).gain s p =
      (first s M t).net.gain s (left s M t p) + (last s M t).net.gain s (right s M t p) +
      (back s n t).gain s (p ∘ Sum.inr) := by
    unfold net gain
    rw [eval_plus,eval_plus]
    rfl
  rw [g,g]
  have eq : (take s M t (insert h T) ∘ Sum.inr) = (pick s M T l h t ∘ Sum.inr) := by
    funext j
    change decide ((insert h T ∩ M).Nonempty) = true
    simp [q.overlap]
  rw [eq]
  have l1 : left s M t (take s M t (insert h T)) = left s M t (pick s M T l h t) := rfl
  have l2 : right s M t (take s M t (insert h T)) = (last s M t).take (insert h T) := rfl
  have l3 : right s M t (pick s M T l h t) = later s M T l t := rfl
  rw [l1,l2,l3,q.new_gain,q.old_gain]
  have := s.bill_gap
  omega

theorem transfer :
    Sequence.Transfer s (insert h T).card M (insert h T) (insert l T) s.gap := by
  intro u
  refine ⟨pick s M T l h u,⟨q.fits s u,?_⟩,q.enter s u,q.exit s u⟩
  rw [q.price]
  have a := (take_packed s M u (insert h T) q.ok).piece (Gate.good _ _ _) (Gate.pos s u)
  exact a.credit

end Gate.Switch
end Twin
