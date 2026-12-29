import Twin.Fragment

namespace Twin.Calendar
open Net Finset
variable {s : Spec} {n C u v z x y : ℕ} {N : Net}
    {H : ℕ → Log} {p : N.Pick} {M : Finset (Fin n)}

def read (n : ℕ) (H : ℕ → Log) (t : ℕ) : Row n := fun i => (H (i.val+1)).z t
def sums (V : Row n) : Row n := fun i => Row.pre V (i.val+1)

structure Point (s : Spec) (C : ℕ) (X : Row n) : Prop where
  cap : ∀ i, X i ≤ C
  div : ∀ i, s.b ∣ X i

/-- Only facts obtained at the first straight test date are needed. -/
structure Sample (s : Spec) (C : ℕ) (M : Finset (Fin n)) (Z : Row n) : Prop where
  blank : M = ∅ → (∑ i, Z i) = C ∧ ∀ i, s.a ∣ Z i ∧ Z i ≤ s.L
  marked : ∀ i ∈ M, Z i + s.a ≤ s.L
  ordinary : M ≠ ∅ → ∀ i ∉ M, s.b ∣ Z i

structure Check (s : Spec) (C : ℕ) (M : Finset (Fin n)) (X Y : Row n) : Prop where
  before : Point s C X
  after : Point s C Y
  mono : Y ≤ X
  fixed : Y = X → ∃ Z, Sample s C M Z ∧ sums Z ≤ X ∧ ∀ i,
    X i ≤ sums Z i + if M = ∅ then 0 else s.a

/-- At each cut, zero or one offered arrival, preceded by enough plain days. -/
def Moves (s : Spec) (N : Net) (r u z y : ℕ) :=
  (∀ j, u < j → j ≤ y → offer N r j = 0) ∨
  ∃ d, z+s.y+s.y < d ∧ d+s.y ≤ y+1 ∧ offer N r d ≤ s.a ∧
    ∀ j, u < j → j ≤ y → j ≠ d → offer N r j = 0

namespace Observed
variable {r : ℕ} (h : Observed s n C N p H u v) (l : 1 ≤ r) (b : r ≤ n)
include h l b

theorem chain (g : u+s.y ≤ x) (k : y < v)
    (a : ∀ j, x+1 < j+s.y → j ≤ y → offer N r j = 0) :
    (H r).stretch s.y x y := by
  intro t lo hi
  apply h.plain _ l b _ (by omega) (by omega)
  intro j je e
  exact a j (by omega) (by omega)

theorem segment (g : u+s.y ≤ z) (d : z ≤ y) (k : y < v) (m : Moves s N r u z y) :
    (H r).stretch s.y (u+s.y) z ∧ (H r).z y ≤ (H r).z z + s.a := by
  have hy := s.hy
  rcases m with free|⟨t,lo,hi,sm,none⟩
  · have a := h.chain l b (x:=u+s.y) le_rfl k (fun j a e => free j (by omega) e)
    have f := (a.weaken g le_rfl).fall d
    exact ⟨a.weaken le_rfl d,by omega⟩
  let w := t-s.y-s.y-1
  have wl : z ≤ w := by unfold w; omega
  have we : w+s.y+s.y+1=t := by unfold w; omega
  have a := h.chain l b (x:=u+s.y) le_rfl (y:=w+s.y+s.y)
    (by omega) (fun j a e => none j (by omega) (by omega) (by omega))
  refine ⟨a.weaken le_rfl (by omega),?_⟩
  have c := (a.weaken g (show w ≤ _ by omega)).fall wl
  have q := Log.reset (a.weaken (g.trans wl) le_rfl) (a:=s.a) (by
    intro j lo hi
    have f := h.reset _ l b j (by omega) (by omega)
    unfold Log.restart
    split
    · next e =>
      have fj : j = t := e.trans we
      rw [fj] at f ⊢; omega
    · next e => rw [none j (by omega) (by omega) (by omega)] at f; omega)
  have e := (h.chain l b (x:=w+s.y+s.y+s.y) (by omega) k
    (fun j f r => none j (by omega) r (by omega))).fall (by omega)
  omega

omit l b in
theorem point (k : u ≤ x) (e : x < v)
    (dv : ∀ r, s.b ∣ front N p r x) : Point s C (read n H x) :=
  ⟨fun _ => h.top _ x k e, fun _ => h.quant _ x k e (dv _)⟩

omit l b in
theorem sample (g : u+s.y+s.y+s.y ≤ z) (d : z ≤ y) (k : y < v)
    (a : Point s C (read n H (u+s.y))) (f : Point s C (read n H y))
    (moves : ∀ r, 1 ≤ r → r ≤ n → Moves s N r u z y)
    (blank : M = ∅ → ∀ r, 1 ≤ r → r ≤ n → ∀ j, u < j → j ≤ y → offer N r j = 0)
    (test : N.level p z = C → ∃ Z, Sample s C M Z ∧ ∀ i : Fin n, sums Z i = front N p (i.val+1) z) :
    Check s C M (read n H (u+s.y)) (read n H y) := by
  have hy := s.hy
  have all (i : Fin n) := h.segment (r:=i.val+1) (by omega) (by omega)
    (by omega) d k (moves _ (by omega) (by omega))
  have up (i : Fin n) : read n H z i ≤ read n H (u+s.y) i := (all i).1.fall (by omega)
  have low (i : Fin n) : read n H y i ≤ read n H z i + s.a := (all i).2
  constructor
  · exact a
  · exact f
  · intro i
    exact Row.round (f.div i) (a.div i) ((low i).trans (Nat.add_le_add_right (up i) _)) s.hab
  intro eq
  have clean (r : ℕ) (l : 1 ≤ r) (b : r ≤ n) (j : ℕ) (lo : z < j+s.y) (e : j ≤ z) :
      (H r).e j = 0 := by
    let i : Fin n := ⟨r-1,by omega⟩
    have ir : i.val+1=r := Nat.sub_add_cancel l
    have le := low i
    rw [eq] at le
    have less : (H (i.val+1)).z (u+s.y) < (H (i.val+1)).z z + s.b :=
      lt_of_le_of_lt le (Nat.add_lt_add_left s.hab _)
    have c := (all i).1.clean less (fun t _ _ => h.div _ t) (t:=j) (by omega) e
    rw [ir] at c
    exact c
  obtain ⟨full,fr⟩ := h.clean _ (by omega) (by omega) clean
  obtain ⟨Z,q,w⟩ := test full
  have r : sums Z = read n H z := funext fun i => (w i).trans (fr _).symm
  refine ⟨Z,q,r ▸ ?_,?_⟩
  · exact up
  intro i
  rw [r,← eq]
  split
  · next e =>
      rw [add_zero]
      exact (h.chain (r:=i.val+1) (by omega) (by omega) (x:=z) (by omega) k
        (fun j lo hi => blank e _ (by omega) (by omega) j (by omega) hi)).fall d
  exact low i

end Observed
end Twin.Calendar
