import Twin.NearPlan

/-! The single exceptional transition and its exact price. -/
namespace Twin
namespace Spec

def extra (s : Spec) := if s.x ≤ s.y then s.ca else 0
def gap (s : Spec) := s.h*s.cb - s.extra

theorem m_two (s : Spec) : 2 ≤ s.m := by
  by_contra! e
  have u : s.m = 1 := by have := s.m_pos; omega
  have p := s.a_mul_m
  rw [u,Nat.mul_one] at p
  have := s.b_le
  have := s.hab
  omega

theorem extra_lt (s : Spec) : s.extra < s.h*s.cb := by
  unfold extra
  split
  · next h =>
      have e : s.m*s.ca ≤ s.h*s.cb := by
        apply Nat.le_of_mul_le_mul_left _ s.scale_pos
        calc
          _ = s.a*s.m*s.x := by unfold scale x; ring
          _ = s.L*s.x := by rw [s.a_mul_m]
          _ ≤ s.L*s.y := Nat.mul_le_mul_left _ h
          _ = s.b*s.h*s.y := by rw [s.b_mul_h]
          _ = _ := by unfold scale y; ring
      have g := Nat.mul_le_mul_right s.ca s.m_two
      have := s.hca
      omega
  · exact Nat.mul_pos s.h_pos s.hcb

theorem gap_pos (s : Spec) : 0 < s.gap := Nat.sub_pos_of_lt s.extra_lt

theorem bill_gap (s : Spec) : s.extra + s.gap = s.h*s.cb :=
  Nat.add_sub_of_le s.extra_lt.le

theorem fault_bit :
    (Reduction.oneTwo 1 1 (by decide) (by decide)).gap = 1 ∧
    (Reduction.oneTwo 1 2 (by decide) (by decide)).gap = 1 := by decide

end Spec

namespace Gate
open Row
variable {n : ℕ} {M T : Finset (Fin n)} {l h : Fin n}

structure Switch (M T : Finset (Fin n)) (l h : Fin n) : Prop where
  low : l ∉ M
  high : h ∈ M
  fresh : l ∉ T
  apart : ∀ i ∈ T, i ∉ M

namespace Switch

variable (q : Switch M T l h) (s : Spec) (t : ℕ)
include q

theorem out : h ∉ T := fun a => q.apart h a q.high

theorem overlap : (insert h T ∩ M) = {h} := by
  ext i
  have := q.apart i
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  by_cases e : i = h
  · subst i
    simp [q.high]
  tauto

theorem ok : (insert h T ∩ M).card ≤ 1 := by rw [q.overlap]; simp

omit q in
def later (s : Spec) (M T : Finset (Fin n)) (l : Fin n) (t : ℕ) : (last s M t).Pick :=
  fun i => decide (i.1 ∈ T ∨ (i.1 = l ∧ s.x ≤ s.y ∧ i.2.val = 0))

omit q in
def pick (s : Spec) (M T : Finset (Fin n)) (l h : Fin n) (t : ℕ) : (net s M t).Pick :=
  Sum.elim (Sum.elim ((first s M t).take (insert h T)) (later s M T l t)) (fun _ => true)

theorem later_num (v : Fin n) :
    (last s M t).chosen (later s M T l t) v =
      (if v ∈ T then (last s M t).num v else 0) +
      (if v = l ∧ s.x ≤ s.y then 1 else 0) := by
  by_cases a : v ∈ T
  · have ne : v ≠ l := by rintro rfl; exact q.fresh a
    simp [Bundle.chosen,later,a,ne]
  by_cases g : v = l ∧ s.x ≤ s.y
  · obtain ⟨rfl,e⟩ := g
    have pos : 0 < (last s M t).num v := by simp [last,q.low,s.m_pos]
    let i := (⟨0,pos⟩ : Fin ((last s M t).num v))
    have p : (Finset.univ.filter fun j : Fin ((last s M t).num v) =>
        later s M T v t ⟨v,j⟩ = true) = {i} := by
      ext j
      simp [a,later,e,Fin.ext_iff,i]
    rw [Bundle.chosen,p]
    simp [a,e]
  · have b (x : ℕ) : ¬(v = l ∧ s.x ≤ s.y ∧ x = 0) :=
      fun e => g ⟨e.1,e.2.1⟩
    simp [Bundle.chosen,later,a,b,g]

theorem before (v : Fin n) :
    z s M t (pick s M T l h t) v =
      mark s T v + (if v = h then s.L-s.a else 0) := by
  have e := take_first s M t (insert h T) v
  change z s M t (take s M t (insert h T)) v = _
  rw [loss,q.overlap] at e
  by_cases g : v = h
  · subst v
    simp [mark,q.out] at e ⊢
    omega
  simp [mark,g] at e ⊢
  exact e

theorem after (v : Fin n) :
    w s M t (pick s M T l h t) v =
      mark s T v + (if v = l ∧ s.x ≤ s.y then s.a else 0) := by
  change (last s M t).row (later s M T l t) v = _
  rw [Bundle.row,q.later_num]
  by_cases a : v ∈ T
  · have ne : v ≠ l := fun eq => q.fresh (eq ▸ a)
    simp [last,q.apart _ a,mark,a,ne]
  by_cases g : v = l
  · subst v
    by_cases e : s.x ≤ s.y <;> simp [last,q.low,mark,a,e]
  simp [mark,a,g]

end Switch
end Gate
end Twin
