import Twin.Strip

namespace Twin.Calendar
open Net Finset
variable {n u w c d m r : ℕ} {s : Spec}

theorem strip_front (p : (strip s u w c d m).Pick) (r t : ℕ) :
    front (strip s u w c d m) p r t =
    if c ≤ r then (strip s u w c d m).level p t else 0 := by
  split
  · next h =>
    unfold front level eval
    apply sum_congr rfl
    intro i _
    have e : ((strip s u w c d m).job i).i ≤ 10*r+5 :=
      (by change 10*c+5 ≤ 10*r+5;omega)
    simp only [e,and_true]
  next h =>
    apply eval_zero
    intro i
    apply if_neg
    change ¬ (_ ∧ _ ∧ 10*c+5 ≤ 10*r+5)
    omega

theorem strip_div (p : (strip s u w c d m).Pick) (t : ℕ) :
    d ∣ (strip s u w c d m).level p t := by
  apply dvd_sum
  intro i _
  dsimp only
  split_ifs <;> first | exact dvd_refl _ | exact dvd_zero _

theorem strip_cap (h : Tiled s d w) (p : (strip s u w c d m).Pick) :
    (strip s u w c d m).level p u ≤ d*m := by
  unfold level
  unfold strip at p ⊢
  rw [bunch_eval,mul_comm d m]
  have e : m*d = ∑ _ : Fin m, d := by simp
  rw [e]
  apply sum_le_sum
  intro x _
  have g := lane_level h.tick (h.endeq u) (t:=u) le_rfl (Nat.lt_add_of_pos_right h.pos)
    d (10*c+5) (10*c+1)
  apply le_trans _ g.le
  unfold level eval
  apply sum_le_sum
  intro j _
  dsimp only [useAll]
  split <;> simp

def slab (s : Spec) (u w : ℕ) (D M : Row n) :=
  stack (fun i => strip s u w (i.val+1) (D i) (M i))

def profile (s : Spec) (u w : ℕ) (D M : Row n) (p : (slab s u w D M).Pick) : Row n :=
  fun i => (strip s u w (i.val+1) (D i) (M i)).level (fun j => p ⟨i,j⟩) u

variable {D M V : Row n}

theorem slab_block (hw : 0 < w) (a : ∀ i, Tiled s (D i) w) (u : ℕ) :
    Block s n (slab s u w D M) u (u+w) :=
  stack_block (Nat.lt_add_of_pos_right hw) (fun i => (a i).street (by omega) (by omega))

theorem slab_straight (s : Spec) (u w : ℕ) (D M : Row n) (r t : ℕ) :
    offer (slab s u w D M) r t = 0 := by
  unfold offer landed slab
  rw [stack_eval]
  exact sum_eq_zero fun i _ => strip_straight s u w (i.val+1) (D i) (M i) r t

theorem slab_count (s : Spec) (u w : ℕ) (D M : Row n) :
    (slab s u w D M).count = ∑ i, M i * (w / s.time (D i)) := by
  rw [slab,stack_count]
  simp only [strip_count]

theorem slab_level (p : (slab s u w D M).Pick) :
    (slab s u w D M).level p u = ∑ i, profile s u w D M p i :=
  stack_eval (fun i => strip s u w (i.val+1) (D i) (M i)) _ _

theorem slab_front (p : (slab s u w D M).Pick) (r : ℕ) :
    front (slab s u w D M) p r u = Row.pre (profile s u w D M p) r := by
  unfold front
  unfold slab at p ⊢
  rw [stack_eval]
  apply sum_congr rfl
  intro i _
  exact strip_front (s:=s) (u:=u) (w:=w) (c:=i.val+1) (d:=D i) (m:=M i)
    (fun j => p ⟨i,j⟩) r u

theorem profile_div (p : (slab s u w D M).Pick) (i : Fin n) : D i ∣ profile s u w D M p i :=
  strip_div (s:=s) (u:=u) (w:=w) (c:=i.val+1) (d:=D i) (m:=M i) _ _

theorem profile_cap (h : ∀ i, Tiled s (D i) w) (p : (slab s u w D M).Pick) (i : Fin n) :
    profile s u w D M p i ≤ D i * M i :=
  strip_cap (c:=i.val+1) (u:=u) (h i) (fun j => p ⟨i,j⟩)

theorem slab_route (h : ∀ i, Tiled s (D i) w) (u : ℕ)
    (g : ∀ i, V i ≤ D i * M i) (dv : ∀ i, D i ∣ V i) :
    Route (slab s u w D M) (∑ i, V i) u (u+w) (Row.pre V) (Row.pre V) := by
  have a := stack_route (A:=fun i => strip s u w (i.val+1) (D i) (M i))
    (C:=V) (fun i => (h i).amount (by omega) u (g i) (dv i))
  exact a

end Twin.Calendar
