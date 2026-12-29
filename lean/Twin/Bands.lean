import Twin.Address

namespace Twin.Net
variable {n k w t u v : ℕ} {s : Spec} {N M : Net} {p : N.Pick} {q : M.Pick}
variable {A B D E : Fin k ↪o Fin n}

theorem Placed.join {x y} (a : Placed s A B t u N p x) (b : Placed s D E u v M q y)
    (g : N.Good s w t u) (f : M.Good s w u v) (lt : t < u) (lv : u < v)
    (move : ∀ i, B i ≤ D i) :
    Placed s A E t v (N.plus M) (Sum.elim p q) (Sum.elim x y) := by
  have cross (i j) (hi : p i = true) (hj : q j = true) : Clear (N.job i) (M.job j) (x i) (y j) := by
    by_cases e : (x i).1 = (y j).1
    · obtain ⟨_,r,hr,_,d⟩ := a.valid i hi
      obtain ⟨_,z,hz,c,_⟩ := b.valid j hj
      have same : r = z := Fin.ext (hr.symm.trans (e.trans hz))
      subst z
      have h1 := g.bounds i
      have h2 := f.bounds j
      refine Or.inr (Or.inr (Or.inl ?_))
      have := move r
      unfold Job.before
      omega
    exact Or.inl e
  constructor
  · rintro (i|j) h
    · obtain ⟨l,z,e,c,_⟩ := a.valid i h
      exact ⟨l,z,e,c,fun a => ((g.bounds i).2.2.trans_lt lv).ne a |>.elim⟩
    · obtain ⟨l,z,e,_,c⟩ := b.valid j h
      exact ⟨l,z,e,fun a => (lt.trans_le (f.bounds j).1).ne a.symm |>.elim,c⟩
  · rintro (i|i) (j|j) n h l
    · exact a.clear i j (fun e => n (congrArg Sum.inl e)) h l
    · exact cross i j h l
    · exact (cross j i l h).symm
    · exact b.clear i j (fun e => n (congrArg Sum.inr e)) h l

end Twin.Net

namespace Twin.Band
open RankPath Net
variable {n k : ℕ} (A : Fin k ↪o Fin n)

theorem liftable {v : Fin n} (h : v ∈ selected A) : ∃ i, A i = v := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  exact ⟨i,e⟩

def index (v : Fin n) :=
  if h : v ∈ selected A then (Fin.find (fun i => A i = v) (liftable A h)).val else 0

theorem at_index (i : Fin k) : index A (A i) = i.val := by
  have h : A i ∈ selected A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [index,dif_pos h]
  exact congrArg Fin.val (A.injective (Fin.find_spec (liftable A h)))

theorem actual {v : Fin n} (a : v ∈ selected A) : ∃ i : Fin k, A i = v ∧ index A v = i.val := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
  exact ⟨i,rfl,at_index _ _⟩

theorem unique {v u : Fin n} (a : v ∈ selected A) (b : u ∈ selected A)
    (e : index A v = index A u) : v = u := by
  obtain ⟨i,rfl,g⟩ := actual A a
  obtain ⟨j,rfl,h⟩ := actual A b
  exact congrArg A (Fin.ext (g.symm.trans (e.trans h)))

variable (B : Bundle n)

def row (j : B.net.Id) := (index A j.1,(B.task j.1).d * j.2.val)

theorem chosen {i : B.net.Id} (a : B.take (selected A) i = true) : i.1 ∈ selected A :=
  of_decide_eq_true a

theorem limit (s : Spec) (h : ∀ v, (B.task v).d * B.num v ≤ s.L) (i : B.net.Id) :
    (B.net.job i).d ∣ (row A B i).2 ∧ (row A B i).2 + (B.net.job i).d ≤ s.L := by
  refine ⟨dvd_mul_right _ _,?_⟩
  change (B.task i.1).d * i.2.val + (B.task i.1).d ≤ _
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left _ i.2.isLt).trans (h _)

theorem distinct (i j : B.net.Id) (ne : i ≠ j) (a : B.take (selected A) i = true)
    (b : B.take (selected A) j = true) :
    Clear (B.net.job i) (B.net.job j) (row A B i) (row A B j) := by
  by_cases e : (row A B i).1 = (row A B j).1
  · have eq := unique A (chosen A B a) (chosen A B b) e
    rcases i with ⟨i,p⟩
    rcases j with ⟨j,q⟩
    change i = j at eq
    subst j
    have dif : p ≠ q := fun h => ne (congrArg (Sigma.mk i) h)
    refine Or.inr (Or.inl ?_)
    let d := (B.task i).d
    change d * p.val + d ≤ d * q.val ∨ d * q.val + d ≤ d * p.val
    rw [← Nat.mul_succ, ← Nat.mul_succ]
    exact (lt_or_gt_of_ne dif).imp (Nat.mul_le_mul_left d) (Nat.mul_le_mul_left d)
  exact Or.inl e

end Twin.Band
