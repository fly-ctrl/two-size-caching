import Twin.Combine

namespace Twin.Gap
open Series Row Sequence

theorem first_ticket {n T : ℕ} {N : Net} {p : N.Pick}
    (s : Spec) (v : N.Tracks p n 0 T) (h : 0 < T) (S : Finset (Fin n))
    (r : ℕ) (hr : r < 2) :
    N.amount (N.ticket p s S) 0 r ≤ (s.a:ℝ) := by
  rw [v.section_sum (Net.ticket_support S)]
  by_cases a : 0 < n
  · let x : Fin n := ⟨0,a⟩
    rw [Finset.sum_eq_single x]
    · simp only [Net.slice,if_true,v.column s S x h]
      split_ifs <;> first | rfl | positivity
    · intro j _ e
      have : j.val ≠ 0 := fun g => e (Fin.ext g)
      simp [Net.slice,show ¬ j.val < r by omega]
    · simp
  · rw [Finset.sum_eq_zero (by intro i _; have := i.isLt; omega)]
    positivity

theorem first_mark {n : ℕ} (s : Spec) (S : Finset (Fin n)) (r : ℕ) (hr : r < 2) :
    pre (Row.mark s S) r ≤ s.L := by
  by_cases a : 0 < n
  · let x : Fin n := ⟨0,a⟩
    rw [pre,Finset.sum_eq_single x]
    · unfold Row.mark
      split_ifs <;> omega
    · intro j _ e
      have : j.val ≠ 0 := fun g => e (Fin.ext g)
      exact if_neg (by omega)
    · simp
  rw [pre,Finset.sum_eq_zero (by intro i _; have := i.isLt; omega)]
  omega

namespace Branch
open Wrap
variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)

def sides (i : ℕ) := body (F i) k
def jobs := network s (sides F k) k r
def Z := score s (sides F k) k r
def width (n k : ℕ) := slots n k+1

theorem width_ge : 2 ≤ width n k := by unfold width slots; omega

theorem fallback (hk : 2 ≤ k) :
    Legal s (sides F k) k 0 r (fun _ => spare n k) :=
  ⟨fun _ _ _ => ⟨spare_card _ (by omega), use_spare _ _⟩,
   fun _ _ _ => below.refl _⟩

theorem lift {S} (a : Legal s F k 0 r S) (hk : 2 ≤ k) :
    Legal s (sides F k) k 0 r (fun i => (S i).map (shift n k).toEmbedding) := by
  constructor
  · intro i h g
    rw [Finset.card_map,sides,real_free _ (by omega)]
    exact a.localSet i h g
  · intro i h g
    rw [below_map]
    exact a.move i h g

theorem reserve (hk : 2 ≤ k) (hr : 0 < r) :
    ∃ p : (jobs s F k r).Pick,
      ((jobs s F k r).splitLine (width n k)).Fits p (k*s.L) ∧
      (jobs s F k r).gain s p = Z s F k r ∧
      ∀ j < 2, (jobs s F k r).load p 0 j ≤ s.L := by
  obtain ⟨p,b,z⟩ := forward (fallback s F k r hk) hr 0
  have a := valid s (sides F k) k r
  have q := (a.packed_iff p).mp b
  rw [← Series.area, Nat.mul_le_mul_left_iff s.scale_pos] at q
  have j := Series.bound _ _ _ _ ((a.split_fit p).mp q.1)
  refine ⟨p,(a.split_fit p).mp q.1,le_antisymm j q.2,?_⟩
  intro i hi
  exact (a.onEntry p i).trans_le ((z i).trans_le (first_mark s _ _ hi))

theorem open_real (hk : 2 ≤ k) (hr : 0 < r) (a : Has s F k r) :
    ∃ p : (jobs s F k r).Pick,
      ((jobs s F k r).splitLine (width n k)).Fits p (k*s.L) ∧
      (jobs s F k r).gain s p = Z s F k r ∧
      ∀ j < 2, (jobs s F k r).load p 0 j = 0 := by
  obtain ⟨S,h⟩ := a
  obtain ⟨p,b,z⟩ := forward (lift s F k r h hk) hr 0
  have a := valid s (sides F k) k r
  have q := (a.packed_iff p).mp b
  rw [← Series.area, Nat.mul_le_mul_left_iff s.scale_pos] at q
  have j := Series.bound _ _ _ _ ((a.split_fit p).mp q.1)
  refine ⟨p,(a.split_fit p).mp q.1,le_antisymm j q.2,?_⟩
  intro i hi
  refine (a.onEntry p i).trans ((z i).trans ?_)
  rw [mark_count,Finset.sum_map]
  apply Finset.sum_eq_zero
  intro v _
  change (if k+1+v.val < i then s.L else 0) = 0
  exact if_neg (by omega)

theorem back (hk : 2 ≤ k) (hr : 0 < r) {p : (jobs s F k r).Pick}
    (h : ((jobs s F k r).splitLine (width n k)).Fits p (k*s.L))
    (z : (jobs s F k r).gain s p = Z s F k r)
    (j : (jobs s F k r).load p 0 1 < s.L) : Has s F k r := by
  have a := valid s (sides F k) k r
  have b : (jobs s F k r).Packed p (k*s.L) 0
      (terminal s 0 (blocks s (sides F k) k 0 r)) := by
    apply (a.packed_iff _).mpr
    rw [← Series.area,Nat.mul_le_mul_left_iff s.scale_pos]
    exact ⟨(a.split_fit _).mpr h,z.ge⟩
  obtain ⟨V,_,run,v⟩ := extract b
  obtain ⟨W,t,y⟩ := backward run hr
  have small : pre V 1 < s.L := ((a.onEntry p 1).trans (v 1)).symm.trans_lt j
  have mono (l : ℕ) (hl : l < r) : below V (Row.mark s (W l)) := by
    induction l with
    | zero => exact y
    | succ m ih => exact (ih (by omega)).trans (t.move m (by omega) (by omega))
  have eq (l : ℕ) (hl : l < r) :
      (backSet (shift n k) (W l)).map (shift n k).toEmbedding = W l := by
    obtain ⟨c,f⟩ := t.localSet l (Nat.zero_le _) (by omega)
    apply backSet_map
    apply real_side (F l) hk c f
    intro u
    have cut := (mono l hl 1).trans_lt small
    rw [mark_count] at cut
    have p := Finset.single_le_sum (f:=fun i : Col n k => if i.val < 1 then s.L else 0)
       (fun _ _ => Nat.zero_le _) u
    exact (not_le.mpr cut) p
  refine ⟨fun l => backSet (shift n k) (W l),?_,?_⟩
  · intro l hl e
    rw [← Finset.card_map (shift n k).toEmbedding, ← real_free _ (k:=k) (by omega),eq _ (by omega)]
    exact t.localSet l hl e
  · intro l hl e
    rw [← below_map (shift n k),eq _ (by omega),eq _ (by omega)]
    exact t.move l hl e
end Branch
end Twin.Gap
