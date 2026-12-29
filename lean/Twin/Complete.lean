import Twin.Sound

/-!
Sufficiency uses a single selection. Each copy on a chosen vertex is selected.
The shared job is used precisely when the marked set meets that selection.
-/
namespace Twin.Gate
open Row
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ) (S : Finset (Fin n))

def take : (net s M t).Pick :=
  Sum.elim (Sum.elim ((first s M t).take S) ((last s M t).take S))
    (fun _ => decide ((S ∩ M).Nonempty))

def loss (s : Spec) (M S : Finset (Fin n)) : Row n :=
  fun v => if v ∈ S ∩ M then s.a else 0

theorem take_last : w s M t (take s M t S) = mark s S := by
  change (last s M t).row ((last s M t).take S) = _
  funext v
  rw [Bundle.take_row]
  by_cases g : v ∈ M <;> simp [last, g, mark]

theorem take_first (v : Fin n) :
    z s M t (take s M t S) v + loss s M S v = mark s S v := by
  change (first s M t).row ((first s M t).take S) v + _ = _
  rw [Bundle.take_row]
  by_cases h : v ∈ S <;> by_cases g : v ∈ M <;> simp [first, h, g, mark, loss, s.a_short]

theorem take_back (ok : (S ∩ M).card ≤ 1) :
    δ s M t (take s M t S) = ∑ v, loss s M S v := by
  change (if decide ((S ∩ M).Nonempty) = true then s.a else 0) = _
  have eq : ∑ v, loss s M S v = (S ∩ M).card * s.a := by
    unfold loss
    rw [← Finset.sum_filter, Finset.sum_const]
    have f : Finset.univ.filter (fun v => v ∈ S ∩ M) = S ∩ M := by ext; simp
    rw [f]
    simp
  simp only [eq, decide_eq_true_eq, ← Finset.card_pos]
  split
  · rw [show (S ∩ M).card = 1 by omega, one_mul]
  · rw [show (S ∩ M).card = 0 by omega, zero_mul]

theorem loss_day {v : Fin n} (h : loss s M S v ≠ 0) : mid s M t v = t+s.x := by
  by_cases hv : v ∈ M
  · simp [mid, hv]
  · simp [loss, hv] at h

theorem take_level (ok : (S ∩ M).card ≤ 1) (u : ℕ) (l : t ≤ u) (r : u < finish s t) :
    (net s M t).level (take s M t S) u = S.card * s.L := by
  rw [level, take_back s M t S ok, take_last, ← mark_sum]
  have e : (if t ≤ u ∧ u < t+s.x then ∑ v, loss s M S v else 0) =
      ∑ v, if t ≤ u ∧ u < t+s.x then loss s M S v else 0 := by
    by_cases h : t ≤ u ∧ u < t+s.x <;> simp [h]
  rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have := take_first s M t S v
  by_cases z0 : loss s M S v = 0
  · split_ifs <;> omega
  · have := loss_day s M t S z0
    split_ifs <;> omega

theorem take_packed (ok : (S ∩ M).card ≤ 1) :
    (net s M t).Packed (take s M t S) (S.card * s.L) t (finish s t) := by
  refine ⟨take_level s M t S ok, ?_⟩
  intro d l h r
  rw [starts_mid _ _ _ _ l, stops_mid _ _ _ _ h, take_last, take_back s M t S ok]
  have e : (if t+s.x = d then ∑ v, loss s M S v else 0) =
      ∑ v, if t+s.x = d then loss s M S v else 0 := by
    by_cases g : t+s.x = d <;> simp [g]
  rw [e, part, part, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have := take_first s M t S v
  by_cases z0 : loss s M S v = 0
  · split_ifs <;> omega
  · have := loss_day s M t S z0
    split_ifs <;> omega

theorem take_enter (ok : (S ∩ M).card ≤ 1) (r : ℕ) :
    (net s M t).starts (take s M t S) t r ≤ pre (mark s S) r := by
  rw [starts_in, take_back s M t S ok]
  by_cases h : n < r
  · rw [if_pos h, pre_end _ h.le, pre_end _ h.le, pre_all, pre_all,
      ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun v _ => take_first s M t S v)
  rw [if_neg h, Nat.add_zero, pre, pre]
  apply Finset.sum_le_sum
  intro v _
  have := take_first s M t S v
  split <;> omega

theorem take_exit (r : ℕ) :
    pre (mark s S) r = (net s M t).stops (take s M t S) (finish s t) r := by
  rw [stops_out, take_last]

theorem pass (ok : (S ∩ M).card ≤ 1) :
    Pass s (S.card * s.L) t M (mark s S) (mark s S) :=
  ⟨mark_state rfl, mark_state rfl, take s M t S, take_packed s M t S ok,
    take_enter s M t S ok, fun r => (take_exit s M t S r).le⟩

end Twin.Gate
