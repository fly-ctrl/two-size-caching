import Twin.Sequence

namespace Twin.Sequence
open Row
variable {n : ℕ} (s : Spec) (t : ℕ) (S : Finset (Fin n))

/-- Explicit Boolean selection over all job identities of all tests. -/
def choose (s : Spec) (t : ℕ) (S : Finset (Fin n)) :
    (A : Tests n) → (build s t A).Pick
  | [] => (check s n t).take S
  | M::A => Sum.elim ((check s n t).take S)
      (Sum.elim (Gate.take s M (t+s.y) S) (choose s (advance s t) S A))

def Compatible (S : Finset (Fin n)) (A : Tests n) :=
  ∀ M ∈ A, (S ∩ M).card ≤ 1

theorem realize {A : Tests n} (ok : Compatible S A) :
    (build s t A).Packed (choose s t S A) (S.card * s.L) t (terminal s t A) ∧
    ∀ r, (build s t A).starts (choose s t S A) t r = pre (mark s S) r := by
  induction A generalizing t with
  | nil =>
    change (check s n t).net.Packed ((check s n t).take S) _ t (terminal s t ([] : Tests n)) ∧
      ∀ r, (check s n t).net.starts ((check s n t).take S) t r = _
    rw [terminal_nil, check.packed, check.take]
    exact ⟨mark_state rfl, fun r => by rw [check.starts, check.take]⟩
  | cons M A ih =>
    have hok := ok M List.mem_cons_self
    have l : Compatible S A := fun N mem => ok N (List.mem_cons_of_mem _ mem)
    obtain ⟨q,h⟩ := ih (advance s t) l
    have hx := Gate.pos s (t+s.y)
    have hz := ends s (advance s t) A
    have ht : t < t+s.y := by have := s.hy; omega
    have gj := (Gate.good s M (t+s.y)).join (good s (advance s t) A) hx.le hz.le
    rw [terminal_cons]
    let p := (check s n t).take S
    let e := Gate.take s M (t+s.y) S
    let y := choose s (advance s t) S A
    let tail : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Pick := Sum.elim e y
    let all : ((check s n t).net.plus ((Gate.net s M (t+s.y)).plus (build s (advance s t) A))).Pick :=
      Sum.elim p tail
    have jt : ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).Packed tail
        (S.card*s.L) (t+s.y) (terminal s (advance s t) A) := by
      apply (Net.packed_plus (Gate.good s M (t+s.y)) (good s (advance s t) A) hx hz tail).mpr
      refine ⟨Gate.take_packed s M (t+s.y) S hok,q,?_⟩
      intro r
      exact le_of_eq ((h r).trans (Gate.take_exit s M (t+s.y) S r))
    constructor
    · apply (Net.packed_plus (check.good s n t) gj ht (hx.trans hz)
        (Sum.elim p tail)).mpr
      refine ⟨?_,jt,?_⟩
      · change (check s n t).net.Packed ((check s n t).take S) _ _ _
        rw [check.packed, check.take]
        exact mark_state rfl
      · intro r
        change ((Gate.net s M (t+s.y)).plus (build s (advance s t) A)).starts tail (t+s.y) r ≤
          (check s n t).net.stops ((check s n t).take S) (t+s.y) r
        rw [Net.starts_plus, (good s (advance s t) A).noStart _ _ _ (.inl hx),
          Nat.add_zero, check.stops, check.take]
        exact Gate.take_enter s M (t+s.y) S hok r
    · intro r
      change ((check s n t).net.plus _).starts all t r = _
      rw [Net.starts_plus, gj.noStart _ _ _ (.inl ht), Nat.add_zero, check.starts]
      exact congrArg (fun V => pre V r) (check.take s n t S)

def copies (A : Tests n) : ℕ → Tests n
  | 0 => []
  | r+1 => A ++ copies A r

variable {A : Tests n}
theorem copies_len (r : ℕ) : (copies A r).length = r * A.length := by
  induction r with
  | zero => simp [copies]
  | succ r ih =>
    rw [copies, List.length_append, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem Compatible.copies {S : Finset (Fin n)} (ok : Compatible S A) (r : ℕ) :
    Compatible S (copies A r) := by
  induction r with
  | zero => simp [Sequence.copies, Compatible]
  | succ r ih =>
    intro M m
    rw [Sequence.copies, List.mem_append] at m
    exact m.elim (ok M) (ih M)

variable {s : Spec} {C : ℕ} {V U : Row n} {r : ℕ}

theorem stationary_between (q : Runs s C (copies A r) V U) (h : potential V < r * s.b) :
    ∃ P, below V P ∧ Runs s C A P P ∧ below P U := by
  induction r generalizing V with
  | zero => simp at h
  | succ r ih =>
    rw [copies] at q
    obtain ⟨W, first, rest⟩ := q.split
    by_cases g : potential V = potential W
    · have eq := first.mono.flat first.initial first.final g.symm
      subst W
      exact ⟨V,below.refl _,first,rest.mono⟩
    have le := first.mono.mono
    have lt : potential W < r * s.b := by
      by_contra! high
      have hg : potential V ≤ potential W + s.b - 1 := by
        rw [Nat.add_mul, Nat.one_mul] at h
        omega
      have e := Row.round first.initial.quantum first.final.quantum
        (a := s.b - 1) (by have := s.hb; omega) (by have := s.hb; omega)
      omega
    obtain ⟨P,l,f,r⟩ := ih rest lt
    exact ⟨P,first.mono.trans l,f,r⟩

def rounds (s : Spec) (n k : ℕ) := n*k*s.h + 1

theorem stable_between {k : ℕ} (q : Runs s (k*s.L) (copies A (rounds s n k)) V U) :
    ∃ P, below V P ∧ Runs s (k*s.L) A P P ∧ below P U := by
  apply stationary_between q
  have eq : rounds s n k * s.b = n * (k * s.L) + s.b := by
    unfold rounds
    calc
      _ = n * (k * (s.b * s.h)) + s.b := by ring
      _ = _ := by rw [s.b_mul_h]
  rw [eq]
  have := q.initial.bound
  have := s.hb
  omega

theorem stable {k : ℕ} (q : Runs s (k*s.L) (copies A (rounds s n k)) V U) :
    ∃ P, Runs s (k*s.L) A P P := by
  obtain ⟨P,_,h,_⟩ := stable_between q
  exact ⟨P,h⟩

end Twin.Sequence
