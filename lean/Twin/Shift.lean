import Twin.Graph
/-!
A concrete transfer. At the end of a complete block, the selected columns
may move to the right before the next checkpoint. The last test still uses
the old columns.
-/
namespace Twin.Sequence
open Row

variable {n : ℕ} {s : Spec} {k : ℕ} {S U : Finset (Fin n)} {M : Finset (Fin n)}
variable {A B : Tests n}

def Offer (s : Spec) (k : ℕ) (S : Finset (Fin n)) (A : Tests n) : Prop :=
  ∀ t, ∃ p : (build s t A).Pick,
    (build s t A).Packed p (k*s.L) t (terminal s t A) ∧
    ∀ r, (build s t A).starts p t r = pre (mark s S) r

theorem same (h : S.card = k) (ok : Compatible S A) : Offer s k S A := by
  subst k
  intro t
  exact ⟨choose s t S A,realize s t S ok⟩

theorem changeAt (h : S.card = k) (ok : (S ∩ M).card ≤ 1)
    (shift : below (mark s S) (mark s U)) (tail : Offer s k U A) :
    Offer s k S (M::A) := by
  subst k
  intro t
  obtain ⟨y,q,inside⟩ := tail (advance s t)
  have hx := Gate.pos s (t+s.y)
  have hz := ends s (advance s t) A
  have ht : t < t+s.y := by have := s.hy; omega
  have gj := (Gate.good s M (t+s.y)).join (good s (advance s t) A) hx.le hz.le
  let p := (check s n t).take S
  let e := Gate.take s M (t+s.y) S
  let mid : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Pick := Sum.elim e y
  let all : ((check s n t).net.plus ((Gate.net s M (t+s.y)).plus (build s (advance s t) A))).Pick :=
    Sum.elim p mid
  have jt : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Packed mid
      (S.card*s.L) (t+s.y) (terminal s (advance s t) A) := by
    apply (Net.packed_plus (Gate.good s M (t+s.y)) (good s (advance s t) A) hx hz mid).mpr
    refine ⟨Gate.take_packed s M (t+s.y) S ok,q,?_⟩
    intro r
    exact le_trans (le_of_eq (inside r))
      (le_trans (shift r) (le_of_eq (Gate.take_exit s M (t+s.y) S r)))
  rw [build,terminal_cons]
  refine ⟨all,?_,?_⟩
  · apply (Net.packed_plus (check.good s n t) gj ht (hx.trans hz)
      (Sum.elim p mid)).mpr
    refine ⟨?_,jt,?_⟩
    · change (check s n t).net.Packed ((check s n t).take S) _ _ _
      rw [check.packed, check.take]
      exact mark_state rfl
    · intro r
      change ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).starts mid (t+s.y) r ≤
        (check s n t).net.stops ((check s n t).take S) (t+s.y) r
      rw [Net.starts_plus, (good s (advance s t) A).noStart _ _ _ (.inl hx),
        Nat.add_zero, check.stops, check.take]
      exact Gate.take_enter s M (t+s.y) S ok r
  · intro r
    rw [Net.starts_plus, gj.noStart _ _ _ (.inl ht), Nat.add_zero, check.starts]
    exact congrArg (fun V => pre V r) (check.take s n t S)

theorem prepend (h : S.card = k) (ok : Compatible S A) (ne : A ≠ [])
    (shift : below (mark s S) (mark s U)) (tail : Offer s k U B) :
    Offer s k S (A ++ B) := by
  induction A with
  | nil => contradiction
  | cons M A ih =>
    rw [List.cons_append]
    have test := ok M List.mem_cons_self
    by_cases e : A = []
    · subst A
      exact changeAt h test shift tail
    · have rest : Compatible S A := fun m q => ok m (List.mem_cons_of_mem _ q)
      exact changeAt h test (below.refl _) (ih rest e)

end Twin.Sequence
