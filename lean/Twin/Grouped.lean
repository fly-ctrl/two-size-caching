import Twin.Lane

namespace Twin.Band
open RankPath Net Gate
noncomputable section
variable {n k : ℕ} (s : Spec) (A : Fin k ↪o Fin n) (t : ℕ) (M : Finset (Fin n))

def slots : (Gate.net s M t).Id → ℕ × ℕ :=
  Sum.elim (Sum.elim (row A (first s M t)) (row A (last s M t))) (fun _ => bridge s A M)

theorem gate :
    Placed s A A t (finish s t) (Gate.net s M t) (Gate.take s M t (selected A))
      (slots s A t M) := by
  constructor
  · rintro ((i|i)|i) h
    · exact front s A t M i h
    · exact rear s A t M i h
    exact fits_back s A t M h
  · rintro ((i|i)|i) ((j|j)|j) e h g
    · exact distinct A _ i j (fun a => e (by rw [a])) h g
    · exact exchange s A t M i j h g
    · exact spare s A t M i h g
    · exact (exchange s A t M j i g h).symm
    · exact distinct A _ i j (fun a => e (by rw [a])) h g
    · exact released s A t M i h g
    · exact (spare s A t M j g h).symm
    · exact (released s A t M j g h).symm
    · exact (e rfl).elim

end
end Twin.Band

namespace Twin.Band
open Row Net RankPath Sequence
variable {n k : ℕ} {s : Spec} {A D : Fin k ↪o Fin n}
variable {M : Finset (Fin n)} {H U : Tests n}

def Alloc (s : Spec) (A : Fin k ↪o Fin n) (H : Tests n) :=
  ∀ t, ∃ (p : (build s t H).Pick) (B : Fin k ↪o Fin n) (x : (build s t H).Id → ℕ × ℕ),
    (build s t H).Packed p (k*s.L) t (terminal s t H) ∧
    (∀ r, (build s t H).starts p t r = pre (mark s (selected A)) r) ∧
    Placed s A B t (terminal s t H) (build s t H) p x

theorem empty : Alloc s A [] := by
  intro t
  rw [build,terminal_nil]
  let S := selected A
  have h := card A
  refine ⟨_,A,_,?_,?_,state s A t⟩
  · rw [check.packed,check.take]
    exact mark_state (congrArg (· * s.L) h)
  · intro r
    rw [check.starts,check.take]

theorem step (ok : (selected A ∩ M).card ≤ 1) (move : ∀ i, A i ≤ D i)
    (tail : Alloc s D H) : Alloc s A (M::H) := by
  intro t
  obtain ⟨y,B,x,q,inside,z⟩ := tail (advance s t)
  have shift := (monotone s A D).mpr move
  have hx := Gate.pos s (t+s.y)
  have hz := ends s (advance s t) H
  have ht : t < t+s.y := by have := s.hy; omega
  have a := Gate.good s M (t+s.y)
  have b := good s (advance s t) H
  have gj := a.join b hx.le hz.le
  have place := (gate s A (t+s.y) M).join z a b hx hz move
  have entire := (state s A t).join place (check.good s n t) gj ht (hx.trans hz) (fun _ => le_rfl)
  let S := selected A
  let p := (check s n t).take S
  let e := Gate.take s M (t+s.y) S
  let mid : ((Gate.net s M (t+s.y)).plus (build s (advance s t) H)).Pick := Sum.elim e y
  have jt : ((Gate.net s M (t+s.y)).plus (build s (advance s t) H)).Packed mid
      (k*s.L) (t+s.y) (terminal s (advance s t) H) := by
    apply (Net.packed_plus a b hx hz mid).mpr
    refine ⟨?_,q,?_⟩
    · have w := Gate.take_packed s M (t+s.y) S ok
      rw [show S.card = k from card A] at w
      exact w
    intro r
    exact le_trans (le_of_eq (inside r))
      (le_trans (shift r) (le_of_eq (Gate.take_exit s M (t+s.y) S r)))
  rw [build,terminal_cons]
  refine ⟨_,B,_,?_,?_,entire⟩
  · apply (Net.packed_plus (check.good s n t) gj ht (hx.trans hz)
      (Sum.elim p mid)).mpr
    refine ⟨?_,jt,?_⟩
    · change (check s n t).net.Packed ((check s n t).take S) _ _ _
      rw [check.packed, check.take]
      exact mark_state (congrArg (· * s.L) (card A))
    · intro r
      change ((Gate.net s M (t+s.y)).plus (build s (advance s t) H)).starts mid (t+s.y) r ≤
        (check s n t).net.stops ((check s n t).take S) (t+s.y) r
      rw [Net.starts_plus, b.noStart _ _ _ (.inl hx),
        Nat.add_zero, check.stops, check.take]
      exact Gate.take_enter s M (t+s.y) S ok r
  · intro r
    erw [Net.starts_plus, gj.noStart _ _ _ (.inl ht), Nat.add_zero, check.starts]
    exact congrArg (fun V => pre V r) (check.take s n t S)

end Twin.Band
