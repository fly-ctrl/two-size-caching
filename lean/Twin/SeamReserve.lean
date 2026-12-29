import Twin.SeamZone

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

def seated (N : Net) (p : N.Pick) (s : Spec) (t W d r a : ℕ) :=
  ∃ k,k ∈ gaps N p t d r ∧ a=start s W N.count d+d*k

structure Extended (N : Net) (p : N.Pick) (s : Spec) (t W d r M U : ℕ)
    (v : Fin U → ℕ) (w : Fin M → ℕ) : Prop where
  view : ∀ k : Fin M,(∃ b : Fin U,k.val=b.val ∧ w k=v b) ∨ seated N p s t W d r (w k)
  own : ∀ k j,k≠j → Apart (w k) d (w j) d

variable {M r : ℕ} {v : Fin U → ℕ} {w : Fin M → ℕ}

theorem seated.range (a : seated N p s t W d r D) (h : d*r=s.L) :
    zone s W N.count d D := by
  obtain ⟨k,f,rfl⟩ := a
  exact in_zone h (mem_range.mp (mem_sdiff.mp f).1)

theorem seated.home (a : seated N p s t W d r D) (u : Gap.Pair.Straight N s T)
    (z : s.size d) (h : d*r=s.L) (k) (b : p k=true) (o : overlap N t k) :
    Apart (Seam.home N s W k) (N.job k).d D d := by
  by_cases q : (N.job k).d=d
  · obtain ⟨i,f,rfl⟩ := a
    unfold Seam.home
    rw [q]
    apply ordered_cells
    intro e
    exact (mem_sdiff.mp f).2 (e ▸ in_busy b o q)
  exact distinct_zone (u.good.sizes k) z q (at_home u W k) (a.range h)

theorem seat (s : Spec) {W d t : ℕ} (a : M=U+(gaps N p t d r).card)
    (h : d*r=s.L)
    (g : ∀ k,InCell W d (v k)) (c : ∀ k j,k≠j → Apart (v k) d (v j) d) :
    ∃ w,Extended N p s t W d r M U v w := by
  let f := gaps N p t d r
  let index (k : Fin M) (b : ¬ k.val<U) : Fin f.card :=
    ⟨k.val-U,by unfold f;omega⟩
  let b (k : Fin M) (l : ¬ k.val<U) := f.orderEmbOfFin rfl (index k l)
  let cell (k : Fin M) (l : ¬ k.val<U) := start s W N.count d+d*b k l
  have e (k) (l) : seated N p s t W d r (cell k l) :=
    ⟨b k l,f.orderEmbOfFin_mem rfl _,rfl⟩
  let w (k : Fin M) := if y : k.val<U then v ⟨_,y⟩ else cell k y
  refine ⟨w,?_,?_⟩
  · intro k
    unfold w
    split
    · rename_i u
      exact Or.inl ⟨⟨_,u⟩,rfl,rfl⟩
    exact Or.inr (e k (by assumption))
  intro k j ne
  unfold w
  split_ifs with l z z
  · exact c _ _ fun eq => ne (Fin.ext (congrArg (@Fin.val U) eq))
  · exact Or.inl ((g _).2.trans (roomLow ((e j z).range h)))
  · exact Or.inr ((g _).2.trans (roomLow ((e k l).range h)))
  apply ordered_cells
  intro eq
  have m := (f.orderEmbOfFin rfl).injective eq
  have q : k.val-U=j.val-U := congrArg Fin.val m
  exact ne (Fin.ext (by omega))

end
end Twin.Seam
