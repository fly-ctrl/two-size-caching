import Twin.Swap
namespace Twin.Gate
open Row Net
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)

/-- The cut includes all events in columns through r, on date u. -/
def firstHere (u r : ℕ) (v : Fin n) := visible ((first s M t).task v) u r
def lastHere (u r : ℕ) (v : Fin n) := visible ((last s M t).task v) u r
def backHere (n t u r : ℕ) := visible ((back s n t).job ()) u r

instance (u r : ℕ) (v : Fin n) : Decidable (firstHere s M t u r v) := by
  unfold firstHere
  infer_instance

instance (u r : ℕ) (v : Fin n) : Decidable (lastHere s M t u r v) := by
  unfold lastHere
  infer_instance

instance (n t u r : ℕ) : Decidable (backHere s n t u r) := by
  unfold backHere
  infer_instance

theorem load_eq (p : (net s M t).Pick) (u r : ℕ) :
    (net s M t).load p u r =
    (∑ v, if firstHere s M t u r v then z s M t p v else 0) +
    (∑ v, if lastHere s M t u r v then w s M t p v else 0) +
      (if backHere s n t u r then δ s M t p else 0) := by
  unfold net load
  rw [eval_plus,eval_plus, Bundle.eval_net,Bundle.eval_net]
  congr 1
  · simp only [firstHere,lastHere,z,w,Bundle.row,ite_mul,zero_mul]
    rfl
  · change (∑ _i : Unit, if p (.inr ()) then
        (if backHere s n t u r then s.a else 0) else 0) = _
    by_cases g : p (.inr ()) = true <;> simp [δ,g]

namespace Switch
variable {M} {T : Finset (Fin n)} {l h : Fin n} (q : Switch M T l h)

theorem common (T : Finset (Fin n)) (u r : ℕ) :
    (∑ v, if firstHere s M t u r v then mark s T v else 0) +
    (∑ v, if lastHere s M t u r v then mark s T v else 0) ≤ T.card*s.L := by
  rw [← mark_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have e : ¬ (firstHere s M t u r v ∧ lastHere s M t u r v) := by
    simp only [firstHere,lastHere,first,last,visible]
    omega
  split_ifs <;> first | omega | grind

include q

theorem extra_fit (u r : ℕ) :
    (if firstHere s M t u r h then s.L-s.a else 0) +
    (if lastHere s M t u r l ∧ s.x ≤ s.y then s.a else 0) +
    (if backHere s n t u r then s.a else 0) ≤ s.L := by
  have e : lastHere s M t u r l → s.x ≤ s.y → ¬backHere s n t u r := by
    simp only [lastHere,last,mid,q.low,if_false,backHere,back,visible]
    omega
  have := s.a_le
  split_ifs <;> first | omega | grind

theorem fits :
    (net s M t).Fits (pick s M T l h t) ((insert h T).card*s.L) := by
  intro u r
  have left :
      (∑ v, if firstHere s M t u r v then z s M t (pick s M T l h t) v else 0) =
      (∑ v, if firstHere s M t u r v then mark s T v else 0) +
      (if firstHere s M t u r h then s.L-s.a else 0) := by
    have eq : (if firstHere s M t u r h then s.L-s.a else 0) =
        ∑ v : Fin n, if v = h then (if firstHere s M t u r v then s.L-s.a else 0) else 0 :=
      by simp
    rw [eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [q.before]
    split_ifs <;> omega
  have right :
      (∑ v, if lastHere s M t u r v then w s M t (pick s M T l h t) v else 0) =
      (∑ v, if lastHere s M t u r v then mark s T v else 0) +
      (if lastHere s M t u r l ∧ s.x ≤ s.y then s.a else 0) := by
    have eq : (if lastHere s M t u r l ∧ s.x ≤ s.y then s.a else 0) =
        ∑ v : Fin n, if v = l then
          (if lastHere s M t u r v ∧ s.x ≤ s.y then s.a else 0) else 0 := by simp
    rw [eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [q.after]
    split_ifs <;> first | omega | grind
  have eq : δ s M t (pick s M T l h t) = s.a := rfl
  rw [load_eq,left,right,eq,Finset.card_insert_of_notMem q.out,Nat.succ_mul]
  have := common (M:=M) s t T u r
  have := q.extra_fit s t u r
  omega

theorem enter (r : ℕ) :
    (net s M t).starts (pick s M T l h t) t r ≤ pre (mark s (insert h T)) r := by
  have a := take_enter s M t (insert h T) q.ok r
  have e : δ s M t (pick s M T l h t) = δ s M t (take s M t (insert h T)) := by
    simp [δ,pick,take,q.overlap]
    rfl
  rw [starts_in,e]
  rw [starts_in] at a
  exact a

theorem exit (r : ℕ) :
    (net s M t).load (pick s M T l h t) (finish s t) r +
      pre (mark s (insert l T)) r ≤ (insert h T).card*s.L := by
  have firstOff (v : Fin n) : ¬firstHere s M t (finish s t) r v := by
    have := (interior s M t v).2
    simp only [firstHere,first,visible]
    omega
  have backOff : ¬backHere s n t (finish s t) r := by
    have := s.hy
    simp only [backHere,back,visible,finish]
    omega
  have e : (insert l T).card = (insert h T).card := by
    rw [Finset.card_insert_of_notMem q.fresh,Finset.card_insert_of_notMem q.out]
  rw [load_eq, if_neg backOff]
  simp only [firstOff,if_false,Finset.sum_const_zero,zero_add,add_zero]
  rw [← e,← mark_sum,pre,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have ne : lastHere s M t (finish s t) r v → ¬ v.val < r := by
    simp only [lastHere,last,visible]
    omega
  rw [q.after]
  by_cases g : v = l
  · subst v
    have := s.a_le
    simp only [mark, q.fresh, Finset.mem_insert, true_or, if_false, if_true]
    split_ifs <;> first | omega | grind
  simp only [g,false_and,if_false,add_zero,mark, Finset.mem_insert,false_or]
  split_ifs <;> first | omega | grind

end Switch
end Twin.Gate
