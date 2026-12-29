import Twin.CapsuleMix
import Twin.CapsulePlainPlan

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)

theorem part_join (V : Row n) (r : ℕ) (h : s.x ≠ s.y) :
    part s M t V (t+s.x) r + part s M t V (t+s.y) r = pre V r := by
  unfold part pre
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases g : v ∈ M <;> simp [mid, g, h, h.symm]

theorem part_same (V : Row n) (r : ℕ) (h : s.x = s.y) :
    part s M t V (t+s.x) r = pre V r := by
  simp [part, mid, h, pre]

variable {s M t} {C : ℕ} {p : (net s M t).Pick}

theorem relay (q : (net s M t).Packed p C t (finish s t)) (r : ℕ) :
    pre (w s M t p) r ≤ pre (z s M t p) r + δ s M t p := by
  have hx := s.hx
  have hy := s.hy
  have bx := q.bal (t+s.x) (by omega) (by unfold finish; omega) r
  rw [starts_mid _ _ _ _ (by omega), stops_mid _ _ _ _ (by unfold finish; omega),
      if_pos rfl] at bx
  by_cases h : s.x = s.y
  · rw [part_same s M t _ _ h, part_same s M t _ _ h] at bx
    exact bx
  have by' := q.bal (t+s.y) (by omega) (by unfold finish; omega) r
  rw [starts_mid _ _ _ _ (by omega), stops_mid _ _ _ _ (by unfold finish; omega),
      if_neg (by omega), Nat.add_zero] at by'
  rw [← part_join s M t _ r h, ← part_join s M t _ r h]
  omega


def board (s : Spec) (M : Finset (Fin n)) (t : ℕ) : Board :=
  ((Copy.group (first s M t)).plus (Copy.group (last s M t))).plus
    ⟨back s n t,fun _ => true⟩

def block (s : Spec) (M : Finset (Fin n)) : Block s n where
  duration := s.x+s.y
  positive := add_pos s.hx s.hy
  out := board s M
  good t := by
    have h := good s M t
    rw [← add_assoc]
    exact ⟨h.bounds,fun i => ⟨(h.cols i).1.trans (by omega),(h.cols i).2.trans (by omega)⟩,
      h.sizes,h.span⟩
  close t p := ⟨w s M t p,by rw [← add_assoc]; exact stops_out s M t p⟩

structure Step (s : Spec) (M : Finset (Fin n)) (V U : Row n) : Prop where
  high : ∀ v,s.b ∣ V v
  low : ∀ v,s.b ∣ U v
  local_data : ∃ Z : Row n, (∀ r,pre Z r≤pre V r ∧ pre U r≤pre Z r+s.a) ∧
    (∀ v,v∈M → Z v+s.a≤2*s.L) ∧ ∀ v,v∉M → s.b∣Z v

variable {V U W : Row n}

theorem derive (a : (block s M).Run C V W) (b : below W U)
    (e : ∀ i,s.b∣V i) (f : ∀ i,s.b∣U i) : Step s M V U := by
  obtain ⟨u,q,g,h,k⟩ := a
  have g' : (net s M u).Packed q C u (finish s u) := by
    unfold finish;rw [add_assoc];exact g
  refine ⟨e,f,z s M u q,?_,fun _ l => marked s M u q l,fun _ l => (ordinary s M u q l).1⟩
  intro r
  have i : (net s M u).starts q u r≤pre V r := h r
  have j : (net s M u).stops q (finish s u) r=pre W r := by
    unfold finish;rw [add_assoc];exact k r
  have i' := (starts_in s M u q r).symm.trans_le i
  have j' := (stops_out s M u q r).symm.trans j
  have := b r
  have := relay g' r
  have := delta_le s M u q
  omega

theorem Step.mono (q : Step s M V U) : below V U := by
  intro r
  obtain ⟨Z,m,_⟩ := q.local_data
  have := m r
  exact Row.round (pre_dvd q.low _) (pre_dvd q.high _) (by omega) s.hab
end Mix

end Twin.Capsule
