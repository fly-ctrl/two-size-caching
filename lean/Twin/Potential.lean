import Twin.Linear
import Mathlib.Data.Int.Interval

/-!
Finite difference constraints. A path need not be stored. We keep enough
information to erase a closing cycle. Bounds will also ensure nonnegative
integer clocks even if all incident inequalities are non-strict.
-/
namespace Twin.Diff
variable {V : Type} {edge : V → V → ℤ → Prop}

structure Closure (e : V → V → ℤ → Prop) (rel : V → V → ℤ → Prop) where
  same : ∀ v, rel v v 0
  step : ∀ {u v w}, e u v w → rel u v w
  join : ∀ {u v t x y}, rel u v x → rel v t y → rel u t (x+y)
  loop : ∀ {v w}, rel v v w → w ≤ 0

inductive Simple (e : V → V → ℤ → Prop) : V → ℤ → List V → Prop
| single (v) : Simple e v 0 [v]
| append {u v x y S} (a : Simple e u x S) (b : e u v y) (h : v ∉ S) :
    Simple e v (x+y) (v :: S)

variable {rel : V → V → ℤ → Prop} {u v : V} {x y : ℤ} {S : List V}

theorem Simple.before (c : Closure edge rel) (p : Simple edge u x S) (h : v ∈ S) :
    ∃ z T, Simple edge v z T ∧ rel v u (x-z) := by
  induction p with
  | single i =>
    have e := List.mem_singleton.mp h
    subst v
    exact ⟨0,[i],.single i,by rw [sub_self]; exact c.same i⟩
  | @append i j s t T a b f ih =>
    rcases List.mem_cons.mp h with rfl | g
    · exact ⟨_,_,.append a b f,by rw [sub_self]; exact c.same _⟩
    · obtain ⟨z,U,p,q⟩ := ih g
      exact ⟨z,U,p,by rw [show s+t-z = s-z+t by ring]; exact c.join q (c.step b)⟩

theorem Simple.close (c : Closure edge rel) (p : Simple edge u x S) (h : edge u v y) :
    ∃ z T, Simple edge v z T ∧ x+y ≤ z := by
  by_cases g : v ∈ S
  · obtain ⟨z,T,r,a⟩ := p.before c g
    have := c.loop (c.join a (c.step h))
    exact ⟨z,T,r,by omega⟩
  · exact ⟨_,_,.append p h g,le_rfl⟩

theorem Simple.nodup (p : Simple edge u x S) : S.Nodup := by
  induction p with
  | single => simp
  | append _ _ f ih => exact List.nodup_cons.mpr ⟨f,ih⟩

theorem Simple.bound (m : ℕ) (h : ∀ i j w, edge i j w → w ≤ m)
    (p : Simple edge u x S) : x ≤ S.length * (m:ℤ) := by
  induction p with
  | single => simp
  | @append i j s t T a b f ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (h i j t b)

theorem simple_potentials [Fintype V] (c : ∀ {i j x w T}, Simple edge i x T →
    edge i j w → ∃ z U, Simple edge j z U ∧ x+w ≤ z) (m : ℕ)
    (h : ∀ i j w, edge i j w → w ≤ m) :
    ∃ P : V → ℕ, (∀ i, P i ≤ Fintype.card V*m) ∧
      ∀ i j w, edge i j w → (P i:ℤ) + w ≤ P j := by
  classical
  let n := Fintype.card V*m
  let A := fun v => (Finset.Icc (0:ℤ) n).filter (fun t => ∃ T, Simple edge v t T)
  have ne (v) : (A v).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,_,.single v⟩⟩
  let b := fun v => (A v).max' (ne v)
  have top (v) := Finset.mem_filter.mp (Finset.max'_mem (A v) (ne v))
  have nn (v) : 0 ≤ b v ∧ b v ≤ (n:ℤ) := Finset.mem_Icc.mp (top v).1
  refine ⟨fun v => (b v).toNat,fun i => by have := nn i; dsimp [n] at *; omega,?_⟩
  intro i j w e
  obtain ⟨T,p⟩ := (top i).2
  obtain ⟨z,U,q,r⟩ := c p e
  have bi := nn i
  have bj := nn j
  change b i + w ≤ z at r
  suffices z ≤ b j by dsimp only; omega
  by_cases a : 0 ≤ z
  · have up : z ≤ (n:ℤ) := by
      unfold n
      rw [Nat.cast_mul]
      exact (q.bound m h).trans (mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr (q.nodup.length_le_card)) (by omega))
    exact Finset.le_max' _ z (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a,up⟩,U,q⟩)
  omega

theorem potentials [Fintype V] (c : Closure edge rel) (m : ℕ)
    (h : ∀ i j w, edge i j w → w ≤ m) :
    ∃ P : V → ℕ, (∀ i, P i ≤ Fintype.card V*m) ∧
      ∀ i j w, edge i j w → (P i:ℤ) + w ≤ P j :=
  simple_potentials (fun p e => p.close c e) m h

end Twin.Diff
