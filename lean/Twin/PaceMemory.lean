import Twin.PaceUpper

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

/-- One accumulator. Read a pair of addressed words, replace the
first, and update the accumulator. Only finite terms will be allowed
to compute the addresses and the transition test. -/
structure Device where
  words : ℕ
  limit : ℕ
  turns : ℕ
  addr : ℕ → ℕ → ℕ
  peer : ℕ → ℕ → ℕ
  test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

abbrev Reg := ℕ → ℕ
abbrev Memory := ℕ → ℕ → ℕ
namespace Device
variable (m : Device)
def small (r : Reg) (a : Memory) (t : ℕ) :=
  r t<m.limit ∧ ∀ i, i<m.words → a t i<m.limit

def legal (r : Reg) (a : Memory) (t : ℕ) :=
  let i := m.addr t (r t)
  let j := m.peer t (r t)
  i<m.words ∧ j<m.words ∧ m.test t (r t) (a t i) (a t j) (r (t+1)) (a (t+1) i) ∧
    ∀ k, k<m.words → k≠i → a (t+1) k=a t k

structure Run (r : Reg) (a : Memory) : Prop where
  start : r 0=0 ∧ ∀ i, i<m.words → a 0 i=0
  sane : ∀ t, t≤m.turns → m.small r a t
  live : ∀ t, t<m.turns → m.legal r a t

def yes := ∃ r a, m.Run r a
def token (t i : ℕ) (z : Card) :=
  z.name<m.limit ∧ z.used<m.limit ∧ z.total<m.limit ∧
  (t=0 → z.name=0 ∧ z.total=0) ∧
  (t<m.turns → m.addr t z.name<m.words ∧ m.peer t z.name<m.words ∧
    (i=m.peer t z.name → z.total=z.used))

def compare (t i : ℕ) (z y : Card) :=
  (i=m.addr t z.name → m.test t z.name z.total z.used y.name y.total) ∧
  (i≠m.addr t z.name → y.total=z.total)

def schema : Scheme where
  lanes := m.words
  labels := m.limit*(m.limit*m.limit)
  steps := m.turns
  localTest t i z := m.token t i (Card.parse m.limit z)
  across _ _ z _ y := (Card.parse m.limit z).name=(Card.parse m.limit y).name ∧
    (Card.parse m.limit z).used=(Card.parse m.limit y).used
  step t i z j y := i=j → m.compare t i (Card.parse m.limit z) (Card.parse m.limit y)

def report (r : Reg) (a : Memory) (t i : ℕ) : Card :=
  ⟨r t,if t<m.turns then a t (m.peer t (r t)) else r t,a t i⟩
end Device

end RAM

end
end Twin.Pace

