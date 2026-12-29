import Twin.Periods

/-! A sufficient certificate for composing actual choices. The subslot
between ends and starts is common to all traffic in a column. -/
namespace Twin.Calendar
open Net

abbrev Port := ℕ → ℕ
def col (r : ℕ) := (r-4)/10
def single (c x : ℕ) : Port := fun r => if c ≤ r then x else 0

def Route (N : Net) (C u v : ℕ) (F G : Port) :=
  ∃ p, N.Packed p C u v ∧
   (∀ r, N.starts p u r ≤ F (col r)) ∧ (∀ r, G (col r) ≤ N.stops p v r)

namespace Route
variable {N M : Net} {s : Spec} {n C D u v z : ℕ} {F G U V : Port}

theorem join (a : Block s n N u v) (b : Block s n M v z)
    (p : Route N C u v F G) (q : Route M C v z U V) (g : U ≤ G) :
    Route (N.plus M) C u z F V := by
  obtain ⟨x,l,i,j⟩ := p
  obtain ⟨y,h,k,m⟩ := q
  let w : (N.plus M).Pick := Sum.elim x y
  refine ⟨w,(packed_plus a.good b.good a.pos b.pos w).mpr
    ⟨l,h,fun r => (k r).trans ((g _).trans (j r))⟩,?_,?_⟩
  · intro r
    rw [starts_plus,b.good.noStart _ u r (.inl a.pos),add_zero]
    exact i r
  intro r
  rw [stops_plus,a.good.noStop _ z r (.inr b.pos),zero_add]
  exact m r

theorem parallel (p : Route N C u v F G) (q : Route M D u v U V) :
    Route (N.plus M) (C+D) u v (F+U) (G+V) := by
  obtain ⟨x,l,i,j⟩ := p
  obtain ⟨y,h,k,m⟩ := q
  let w : (N.plus M).Pick := Sum.elim x y
  refine ⟨w,⟨?_,?_⟩,?_,?_⟩
  · intro t a b
    rw [level_plus]
    exact congrArg₂ (· + ·) (l.full t a b) (h.full t a b)
  · intro t a b r
    rw [starts_plus,stops_plus]
    exact Nat.add_le_add (l.bal t a b r) (h.bal t a b r)
  · intro r
    rw [starts_plus]; exact Nat.add_le_add (i r) (k r)
  intro r
  rw [stops_plus]; exact Nat.add_le_add (j r) (m r)

theorem adapt (p : Route N C u v F G) (a : F ≤ U) (b : V ≤ G) :
    Route N C u v U V := by
  obtain ⟨x,l,i,j⟩ := p
  exact ⟨x,l,fun r => (i r).trans (a _),fun r => (b _).trans (j r)⟩

end Route

theorem parallel_block {s : Spec} {n u v : ℕ} {N M : Net}
    (a : Block s n N u v) (b : Block s n M u v) : Block s n (N.plus M) u v := by
  refine ⟨a.good.plus b.good,?_,a.pos⟩
  rintro (i|i)
  · exact a.street i
  exact b.street i

end Twin.Calendar
