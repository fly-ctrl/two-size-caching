import Twin.Dynamic

/-!
A composition lemma for feasible sections, even if some dates are not full.
The credit is the lost profit, measured in the original integral units.
-/
namespace Twin.Net
variable {N M : Net} {s : Spec} {w u v z C d e : ℕ} {p : N.Pick} {q : M.Pick}

structure Piece (N : Net) (s : Spec) (p : N.Pick) (C u v d : ℕ) : Prop where
  fits : N.Fits p C
  credit : s.scale * (N.gain s p + d) = (v-u) * C

theorem Good.beyond (a : N.Good s w u v) (p : N.Pick) (t r : ℕ) (ht : t < u ∨ v < t) :
    N.load p t r = 0 := by
  apply eval_zero
  intro i
  have := a.bounds i
  apply if_neg
  unfold visible
  omega

theorem Good.onEntry (a : N.Good s w u v) (p : N.Pick) (r : ℕ) :
    N.load p u r = N.starts p u r := by
  unfold load starts eval
  apply Finset.sum_congr rfl
  intro i _
  have b := a.bounds i
  have h : visible (N.job i) u r ↔ (N.job i).l = u ∧ (N.job i).i ≤ r := by
    unfold visible
    omega
  simp [h]

theorem Packed.onExit (b : N.Packed p C u v) (a : N.Good s w u v) (h : u < v) (r : ℕ) :
    N.load p v r + N.stops p v r = C := by
  have eq := (a.widen (Nat.zero_le _) le_rfl).account p v r (by omega)
  rw [a.noStart _ _ _ (.inr le_rfl),Nat.add_zero,b.full _ (by omega) (by omega)] at eq
  exact eq

theorem Packed.piece (b : N.Packed p C u v) (a : N.Good s w u v) (h : u < v) :
    N.Piece s p C u v 0 := by
  have g := a.widen (Nat.zero_le _) le_rfl
  constructor
  · intro t r
    by_cases l : t < u ∨ v < t
    · rw [a.beyond p _ _ l]
      omega
    by_cases t0 : t = 0
    · subst t
      exact (g.first p r).trans_eq (b.full _ (by omega) (by omega))
    by_cases y : t = u
    · subst t
      rw [a.onEntry p]
      apply le_trans _ (b.full _ le_rfl h).le
      unfold starts level eval
      apply Finset.sum_le_sum
      intro i _
      have := a.bounds i
      dsimp only
      split_ifs <;> omega
    by_cases x : t = v
    · subst t
      exact (Nat.le_add_right _ _).trans_eq (b.onExit a h r)
    have := g.account p t r (by omega)
    have := b.bal t (by omega) (by omega) r
    have := b.full (t-1) (by omega) (by omega)
    omega
  · rw [Nat.add_zero,g.area]
    calc
      _ = ∑ t ∈ Finset.range v, if u ≤ t then C else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        split
        · next l => exact b.full _ l (Finset.mem_range.mp ht)
        · next l => exact a.off _ _ (.inl (by omega))
      _ = _ := by
        rw [← Finset.sum_filter]
        have q : (Finset.range v).filter (fun t => u ≤ t) = Finset.Ico u v := by
          ext
          simp [and_comm]
        rw [q,Finset.sum_const,Nat.card_Ico,smul_eq_mul]

theorem Piece.join (a : N.Good s w u v) (b : M.Good s w v z) (h : u ≤ v) (g : v ≤ z)
    (P : N.Piece s p C u v d) (Q : M.Piece s q C v z e)
    (meet : ∀ r, N.load p v r + M.starts q v r ≤ C) :
    (N.plus M).Piece s (Sum.elim p q) C u z (d+e) := by
  let R : (N.plus M).Pick := Sum.elim p q
  change (N.plus M).Piece s R C u z (d+e)
  constructor
  · intro t r
    unfold load
    rw [eval_plus]
    change N.load p t r + M.load q t r ≤ C
    rcases lt_trichotomy t v with a1|a1|a1
    · rw [b.beyond _ _ _ (.inl a1),Nat.add_zero]
      exact P.fits _ _
    · subst t
      rw [b.onEntry]
      exact meet _
    · rw [a.beyond _ _ _ (.inr a1),Nat.zero_add]
      exact Q.fits _ _
  · unfold gain
    rw [eval_plus]
    change s.scale * (N.gain s p + M.gain s q + (d+e)) = _
    rw [add_add_add_comm, Nat.mul_add, P.credit,Q.credit,← Nat.add_mul]
    congr 1
    omega

end Twin.Net
