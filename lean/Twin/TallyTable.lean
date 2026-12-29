import Twin.TallyComplete

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}
variable {g : Item v c} {G : List (Item v c)}

def test (s : Spec) (m j : ℕ) :=
  Gap.accepts s ((Gap.smallest s+(m-j):ℕ):ℤ)

def extend (s : Spec) (m : ℕ) (Q : Finset ℕ) :=
  if ∃ j∈Q,test s m j=true then insert m Q else Q

def table (s : Spec) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => extend s (n+1) (table s n)

theorem test_iff (s : Spec) (m j) : test s m j=true ↔ step s (m-j) := by
  rw [test,Gap.smallest_eq,Gap.accepts_spec]
  rfl

theorem pull (h : Blow s (n+1)) : ∃ j, j≤n ∧ Blow s j ∧ step s (n+1-j) := by
  generalize f : n+1=m at h
  cases h with
  | zero => omega
  | @more i j g d k =>
    exact ⟨j,by omega,k,by rwa [Nat.add_sub_cancel]⟩

theorem table_iff (s n d) :
    d∈table s n ↔ d≤n ∧ Blow s d := by
  induction n generalizing d with
  | zero =>
    rw [table,mem_singleton]
    exact ⟨fun e => ⟨e.le,e.symm ▸ Blow.zero⟩,fun e => Nat.eq_zero_of_le_zero e.1⟩
  | succ n ih =>
    have p : (∃ j∈table s n,test s (n+1) j=true) ↔ Blow s (n+1) := by
      constructor
      · rintro ⟨j,a,b⟩
        obtain ⟨h,g⟩ := (ih j).mp a
        have v := Blow.more (show 0<n+1-j by omega)
          ((test_iff ..).mp b) g
        rwa [Nat.sub_add_cancel (by omega : j≤n+1)] at v
      intro e
      obtain ⟨k,l,a,g⟩ := pull e
      exact ⟨k,(ih k).mpr ⟨l,a⟩,(test_iff ..).mpr g⟩
    rw [table,extend]
    split
    · rename_i h
      rw [mem_insert,ih]
      constructor
      · rintro (rfl|⟨b,g⟩)
        · exact ⟨le_rfl,p.mp h⟩
        exact ⟨by omega,g⟩
      exact fun e => (eq_or_lt_of_le e.1).imp id fun a => ⟨by omega,e.2⟩
    rename_i h
    rw [ih]
    refine ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨?_,a.2⟩⟩
    have : d≠n+1 := fun f => h (p.mpr (f ▸ a.2))
    omega

end
end Twin.Tally
