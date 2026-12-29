import Twin.PolyComplete

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

structure Rule where
  source : ℕ
  read : ℕ
  target : ℕ
  write : ℕ
  direction : ℕ
  deriving DecidableEq

structure Machine where
  start : ℕ
  table : Finset Rule
  final : Finset ℕ

structure Config where
  state : ℕ
  head : ℕ
  memory : ℕ → ℕ

def move (i d : ℕ) := if d=0 then i else if d=1 then i-1 else i+1

theorem move_le (i d : ℕ) : move i d≤i+1 := by unfold move; split_ifs <;> omega

def initial (x : Data) (i : ℕ) :=
  if i<x.length then if flag x i then 2 else 1 else 0

def Machine.first (M : Machine) (x : Data) : Config := ⟨M.start,0,initial x⟩

variable (M : Machine)

/-- Insertions of idle steps pad a computation to the horizon. -/
def Machine.permit (q a u b d : ℕ) :=
  (q=u ∧ a=b ∧ d=0) ∨ Rule.mk q a u b d ∈ M.table

def Machine.step (c e : Config) := ∃ b d,
    M.permit c.state (c.memory c.head) e.state b d ∧
    e.head=move c.head d ∧ ∀ i, e.memory i=(if i=c.head then b else c.memory i)

def Machine.run (x : Data) (T : ℕ) (h : ℕ → Config) :=
  h 0=M.first x ∧ (∀ t, t<T → M.step (h t) (h (t+1))) ∧ (h T).state ∈ M.final

def Machine.accepts (x : Data) (T : ℕ) := ∃ h, M.run x T h

def NP (A : Language) := ∃ (M : Machine) (d : ℕ),
  ∀ x, A x ↔ M.accepts x ((x.length+2)^d)

theorem idle (c : Config) : M.step c c := by
  refine ⟨c.memory c.head,0,.inl ⟨rfl,rfl,rfl⟩,rfl,?_⟩
  intro i
  split
  · next h => rw [h]
  rfl

theorem padded (x : Data) (S T : ℕ) (a : S≤T) (b : M.accepts x S) : M.accepts x T := by
  obtain ⟨h,k,p,e⟩ := b
  refine ⟨fun t => h (min t S),?_,?_,?_⟩
  · simpa using k
  · intro t _
    by_cases y : t<S
    · simp only [min_eq_left y.le,min_eq_left (show t+1≤S from y)]
      exact p t y
    simp only [min_eq_right (show S≤t by omega),min_eq_right (show S≤t+1 by omega)]
    exact idle M _
  simpa [min_eq_right a] using e

end TM

end
end Twin.Poly

