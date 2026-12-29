import Twin.Join

/-! Composition of ordinary tests with one deliberately nonfull test. -/
namespace Twin.Sequence
open Row
variable {n : ℕ} {s : Spec} {k d e : ℕ} {S U : Finset (Fin n)} {M : Finset (Fin n)}
variable {A B : Tests n}

def Transfer (s : Spec) (k : ℕ) (M S U : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ t, ∃ p : (Gate.net s M t).Pick,
    (Gate.net s M t).Piece s p (k*s.L) t (Gate.finish s t) d ∧
    (∀ r, (Gate.net s M t).starts p t r ≤ pre (mark s S) r) ∧
    (∀ r, (Gate.net s M t).load p (Gate.finish s t) r + pre (mark s U) r ≤ k*s.L)

def Near (s : Spec) (k : ℕ) (S : Finset (Fin n)) (A : Tests n) (d : ℕ) : Prop :=
  ∀ t, ∃ p : (build s t A).Pick,
    (build s t A).Piece s p (k*s.L) t (terminal s t A) d ∧
    ∀ r, (build s t A).starts p t r = pre (mark s S) r

theorem Offer.near (h : Offer s k S A) : Near s k S A 0 := by
  intro t
  obtain ⟨p,z,r⟩ := h t
  exact ⟨p,z.piece (good _ _ _) (ends _ _ _),r⟩

theorem keep (c : S.card = k) (h : (S ∩ M).card ≤ 1) : Transfer s k M S S 0 := by
  subst k
  intro t
  have p := Gate.take_packed s M t S h
  have g := Gate.good s M t
  have f := Gate.pos s t
  refine ⟨_,p.piece g f,Gate.take_enter _ _ _ _ h,?_⟩
  intro r
  rw [Gate.take_exit s M t S]
  exact (p.onExit g f r).le

theorem link (c : S.card = k) (x : Transfer s k M S U d) (tail : Near s k U A e) :
    Near s k S (M::A) (d+e) := by
  subst k
  intro t
  obtain ⟨p,z,left,right⟩ := x (t+s.y)
  obtain ⟨y,q,inside⟩ := tail (advance s t)
  have hx := Gate.pos s (t+s.y)
  have hz := ends s (advance s t) A
  have ht : t < t+s.y := by have := s.hy; omega
  have g := Gate.good s M (t+s.y)
  have g' := good s (advance s t) A
  have gj := g.join g' hx.le hz.le
  let a := (check s n t).take S
  let mid : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Pick := Sum.elim p y
  let all : ((check s n t).net.plus ((Gate.net s M (t+s.y)).plus (build s (advance s t) A))).Pick :=
    Sum.elim a mid
  have m : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Piece s mid
      (S.card*s.L) (t+s.y) (terminal s (advance s t) A) (d+e) := by
    apply Net.Piece.join g g' hx.le hz.le z q
    intro r
    exact (Nat.add_le_add_left (inside r).le _).trans (right r)
  have b : (check s n t).net.Packed a (S.card*s.L) t (t+s.y) := by
    rw [check.packed,check.take]
    exact mark_state rfl
  rw [build,terminal_cons]
  refine ⟨all,?_,?_⟩
  · have p0 := b.piece (check.good _ _ _) ht
    have meets : ∀ r, (check s n t).net.load a (t+s.y) r +
        ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).starts mid (t+s.y) r ≤
          S.card*s.L := by
      intro r
      rw [Net.starts_plus,g'.noStart _ _ _ (.inl hx),Nat.add_zero]
      have eq := b.onExit (check.good _ _ _) ht r
      rw [check.stops,check.take] at eq
      exact (Nat.add_le_add_left (left r) _).trans_eq eq
    have j := Net.Piece.join (check.good _ _ _) gj ht.le (hx.trans hz).le p0 m meets
    rw [Nat.zero_add] at j
    exact j
  · intro r
    rw [Net.starts_plus, gj.noStart _ _ _ (.inl ht), Nat.add_zero, check.starts]
    exact congrArg (fun V => pre V r) (check.take s n t S)

theorem extend (c : S.card = k) (ok : Compatible S A)
    (tail : Near s k S B d) : Near s k S (A ++ B) d := by
  induction A with
  | nil => exact tail
  | cons M A ih =>
    have r := ih (fun u h => ok u (List.mem_cons_of_mem _ h))
    have x := link c (keep c (ok M List.mem_cons_self)) r
    rw [Nat.zero_add] at x
    exact x

end Twin.Sequence
