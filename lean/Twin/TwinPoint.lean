import Twin.Selection

namespace Twin.Calendar
open Net
variable {n k u : ℕ} {s : Spec} {N K : Net} {p : N.Pick} {A : Tests n}

def Pin (N : Net) (p : N.Pick) (n : ℕ) (s : Spec) := (fold N).Anchor p n s

theorem Pin.left (a : Pin N p n s) (q : K.Pick) : Pin (N.plus K) (Sum.elim p q) n s := by
  intro c
  obtain ⟨j,h⟩ := a c
  exact ⟨.inl j,h⟩

theorem Pin.right (a : Pin N p n s) (q : K.Pick) : Pin (K.plus N) (Sum.elim q p) n s := by
  intro c
  obtain ⟨j,h⟩ := a c
  exact ⟨.inr j,h⟩

theorem empty_pin :
    Pin (debit s (∅ : Finset (Fin n)) u) (debitP s _ u) n s := by
  let d := testSize s (∅ : Finset (Fin n))
  let m := testMult s (∅ : Finset (Fin n))
  have a : Pin (slab s u (testLen s) d m) (first s u (testLen s) d m) n s := by
    intro c
    have g : 0 < m c := by simp [m,testMult,s.m_pos]
    have h := (test_tiles s ∅ c).many
    let i : (slab s u (testLen s) d m).Id := ⟨c,⟨0,g⟩,⟨0,h⟩⟩
    exact ⟨i,by exact decide_eq_true rfl,(slab_column i).1,
      show d c=s.a by simp [d,testSize]⟩
  exact a.left _

theorem pin (h : ∅ ∈ A) : Pin (build s u A) (seriesP s u A) n s := by
  induction A generalizing u with
  | nil => simp at h
  | cons M A ih =>
    rcases List.mem_cons.mp h with e|e
    · subst M
      have a := empty_pin (s:=s) (n:=n) (u:=u+pause s)
      have z : Pin (stair s (∅ : Finset (Fin n)) (u+pause s) (hops ∅))
          (stairP s ∅ (u+pause s) (hops (∅ : Finset (Fin n)))) n s := by
        simp only [hops]
        exact a
      exact (z.right (restP s n u)).left _
    exact (ih (u:=nextDate s u M) e).right _

theorem mask_pin (h : ∅ ∈ A) : Pin (net s A) (mask s A) n s :=
  (((pin (s:=s) (u:=start s) h).right (restP s n 0)).left (restP s n (finish s A))).left _

noncomputable section

def point (s : Spec) (A : Tests n) (k : ℕ) (h : k*s.m ≤ n) :=
  (fold (net s A)).ticket (mask s A) s (Reduction.activeSet s k h)

theorem supported (b : k*s.m ≤ n) : restricted n (net s A) (point s A k b) := by
  intro i h
  apply (allD s A).side i
  by_contra d
  exact h (ticket_support _ _ d)

theorem certifies (s : Spec) (A : Tests n) (k : ℕ) (h : k*s.m ≤ n) (e : ∅ ∈ A) :
    let L := path s A
    let y := point s A k h
    (∀ i, y i=0 ∨ y i=s.a) ∧ L.opt s (L.LP (k*s.L)) (target s A k) y ∧
      L.opt s (L.forcedLP (k*s.L+s.b)) (target s A k) y := by
  have c : (Reduction.activeSet s k h).card * s.a = k*s.L := by
    rw [Reduction.card_active, Nat.mul_assoc, Nat.mul_comm s.m, s.a_mul_m]
  have p := (allD s A).track.optimum (fold_good (net_good s A)) (by omega)
    (mask_pin e) _ c (exact_fee s A k)
  have a : Aligned s n (length s A) (base s A) :=
    ⟨(base_block s A).street,(base_block s A).good,(base_calm s A).sync⟩
  have b : s.y+s.y ≤ length s A := by unfold length;have := pause_len s;omega
  refine ⟨?_,a.opt_transfer b (at_end s A) (supported h) (exact_fee s A k) p⟩
  intro i
  unfold point ticket;split <;> simp

end
end Twin.Calendar
