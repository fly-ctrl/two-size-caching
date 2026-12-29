import Twin.Complete

namespace Twin
open Row

abbrev Tests (n : ℕ) := List (Finset (Fin n))

def advance (s : Spec) (t : ℕ) := Gate.finish s (t+s.y)
def duration (s : Spec) := s.y + s.x + s.y
def terminal {n : ℕ} (s : Spec) (t : ℕ) (A : Tests n) := t + A.length * duration s + s.y

namespace Sequence
variable {n : ℕ} (s : Spec) (t : ℕ) (A : Tests n) (M : Finset (Fin n))

theorem next : t < advance s t := by
  have := s.hy
  exact lt_trans (by omega : t < t+s.y) (Gate.pos s (t+s.y))

theorem ends : t < terminal s t A := by
  have := s.hy
  unfold terminal
  omega

@[simp] theorem terminal_nil : terminal s t ([] : Tests n) = t+s.y := by
  simp [terminal]

theorem terminal_cons : terminal s t (M::A) = terminal s (advance s t) A := by
  simp only [terminal, List.length_cons, advance, duration, Gate.finish]
  ring

def build (s : Spec) (t : ℕ) : Tests n → Net
  | [] => (check s n t).net
  | M::A => (check s n t).net.plus
      ((Gate.net s M (t+s.y)).plus (build s (advance s t) A))

theorem good : (build s t A).Good s (n+1) t (terminal s t A) := by
  induction A generalizing t with
  | nil => rw [build, terminal_nil]; exact check.good _ _ _
  | cons M A ih =>
    rw [build, terminal_cons]
    have h := Gate.pos s (t+s.y)
    have q := ends s (advance s t) A
    exact (check.good s n t).join
      ((Gate.good s M (t+s.y)).join (ih _) h.le q.le)
      (Nat.le_add_right _ _) (h.le.trans q.le)

theorem count :
    (build s t A).count + (A.map Finset.card).sum =
      n*s.h + A.length * (n*(s.m + 2*s.h) + 1) := by
  induction A generalizing t with
  | nil => simp [build, check.count]
  | cons M A ih =>
    simp only [build, Net.count_plus, check.count, List.map_cons, List.sum_cons, List.length_cons]
    have e := Gate.count s M (t+s.y)
    specialize ih (advance s t)
    unfold advance at *
    rw [Nat.add_mul, one_mul]
    have d : n*(s.m + 2*s.h) = n*(s.m + s.h) + n*s.h := by ring
    rw [d] at ih ⊢
    simp only [Net.count_plus] at e
    omega

/-- A trace for reading off necessary conditions from a concrete selection. -/
inductive Runs (s : Spec) (C : ℕ) : Tests n → Row n → Row n → Prop
  | nil {V} : State s C V → Runs s C [] V V
  | cons {V W U M A t} : Gate.Pass s C t M V W → Runs s C A W U → Runs s C (M::A) V U

variable {s t A M} {C : ℕ} {V W U : Row n}

theorem Runs.initial (q : Runs s C A V U) : State s C V := by
  cases q with
  | nil h => exact h
  | cons g _ => exact g.before

theorem Runs.final (q : Runs s C A V U) : State s C U := by
  induction q with
  | nil h => exact h
  | cons _ _ ih => exact ih

theorem Runs.mono (q : Runs s C A V U) : Row.below V U := by
  induction q with
  | nil => exact Row.below.refl _
  | cons g _ ih => exact g.mono.trans ih

theorem Runs.split {B : Tests n} (q : Runs s C (A ++ B) V U) :
    ∃ W, Runs s C A V W ∧ Runs s C B W U := by
  induction A generalizing V with
  | nil => exact ⟨V, .nil q.initial, q⟩
  | cons M A ih =>
    rw [List.cons_append] at q
    cases q with
    | cons g r =>
      obtain ⟨W,p,h⟩ := ih r
      exact ⟨W,.cons g p,h⟩

theorem Runs.fixed (q : Runs s C A V V) (m : M ∈ A) : ∃ t, Gate.Pass s C t M V V := by
  induction A generalizing V with
  | nil => simp at m
  | cons N A ih =>
    cases q with
    | @cons _ W _ _ _ t g u =>
      have e := g.mono.antisymm u.mono
      subst W
      rcases List.mem_cons.mp m with rfl|hm
      · exact ⟨t,g⟩
      · exact ih u hm

theorem extract {p : (build s t A).Pick}
    (q : (build s t A).Packed p C t (terminal s t A)) :
    ∃ V U, Runs s C A V U ∧ ∀ r, (build s t A).starts p t r = pre V r := by
  induction A generalizing t with
  | nil =>
    simp only [build, terminal_nil] at *
    exact ⟨_, _, .nil ((check.packed s n t p).mp q), check.starts s n t p⟩
  | cons M A ih =>
    simp only [build, terminal_cons] at p q ⊢
    have hx := Gate.pos s (t+s.y)
    have hz := ends s (advance s t) A
    have ht : t < t+s.y := by have := s.hy; omega
    have gj := (Gate.good s M (t+s.y)).join (good s (advance s t) A) hx.le hz.le
    obtain ⟨q0,q1,k0⟩ := (Net.packed_plus (check.good s n t) gj ht (hx.trans hz) p).mp q
    obtain ⟨qg,q2,k1⟩ := (Net.packed_plus (Gate.good s M (t+s.y))
      (good s (advance s t) A) hx hz _).mp q1
    obtain ⟨W,U,q3,sw⟩ := ih (t := advance s t) q2
    have v := (check.packed s n t _).mp q0
    refine ⟨_, U, .cons ⟨v,q3.initial,_,qg,?_,?_⟩ q3, ?_⟩
    · intro r
      specialize k0 r
      rw [Net.starts_plus, (good s (advance s t) A).noStart _ _ _ (.inl hx),
        Nat.add_zero, check.stops] at k0
      exact k0
    · intro r
      rw [← sw r]
      exact k1 r
    · intro r
      rw [Net.starts_plus, gj.noStart _ _ _ (.inl ht), Nat.add_zero, check.starts]

end Sequence
end Twin
