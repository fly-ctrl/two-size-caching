import Twin.EchoCost

namespace Twin
variable {I J : Type}

def Line.Distant (L : Line I) (W : ℕ) : Prop :=
  ∀ i, ∃ U : Finset I, W ≤ ∑ j ∈ U, L.size j ∧
    ∀ j ∈ U, j ≠ i ∧ ∃ b, L.l i < L.atTime (j,b) ∧ L.atTime (j,b) < L.r i

def Input.Distant (V : Input I) (W : ℕ) : Prop :=
  ∀ x y, x < y → V.req x = V.req y → ∃ U : Finset I,
    W ≤ ∑ j ∈ U, V.size j ∧
    ∀ j ∈ U, j ≠ V.req x ∧ ∃ z, x < z ∧ z < y ∧ V.req z = j

def Wire.Distant (V : Wire) (W : ℕ) : Prop :=
  ∃ b : V.Ok, (V.input b).Distant W

variable {W : ℕ}

theorem Input.Same.distant {V : Input I} {U : Input J} {p : I ≃ J} (a : V.Same U p)
    (h : V.Distant W) : U.Distant W := by
  intro x y xy e
  rw [a.atSlot (x.cast a.length.symm) x rfl,a.atSlot (y.cast a.length.symm) y rfl,
    p.injective.eq_iff] at e
  obtain ⟨F,b,u⟩ := h _ _ xy e
  refine ⟨F.map p.toEmbedding,?_,?_⟩
  · simpa only [Finset.sum_map,Equiv.toEmbedding_apply,a.sizes] using
      (show W ≤ ∑ j ∈ F, V.size j from b)
  intro j hj
  obtain ⟨i,m,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨n,z,l,r,t⟩ := u i m
  rw [a.atSlot (x.cast a.length.symm) x rfl,Equiv.toEmbedding_apply,p.injective.ne_iff]
  exact ⟨n,z.cast a.length,l,r,(a.atSlot z _ rfl).trans (congrArg p t)⟩

variable [Fintype I] {s : Spec} {L : Line I}

theorem Line.Word.distant (a : L.Word s) (h : L.Distant W) :
    a.input.Distant W := by
  intro x y xy e
  let i := a.req x
  have u := (a.twice x i).mp rfl
  have v := (a.twice y i).mp e.symm
  have o := a.order i
  change x.val < y.val at xy
  obtain ⟨F,b,q⟩ := h i
  refine ⟨F,b,?_⟩
  intro j hj
  obtain ⟨n,z,l,r⟩ := q j hj
  exact ⟨n,a.slot (j,z),show x.val < L.atTime (j,z) by omega,
    show L.atTime (j,z) < y.val by omega,a.req_slot _ _⟩

theorem Line.Word.as_list (a : L.Word s) (c : Number I) (h : L.Distant W) :
    (Wire.encode a.input c).Distant W :=
  ⟨Wire.encode_ok _ _,(Wire.same a.input c _).distant (a.distant h)⟩

namespace Echo
variable {d R : ℕ}

def bunch (I : Type) {d R : ℕ} (e : I × Bool) (j : Fin R) : Fin d ↪ Id I d R where
  toFun k := .inr (e,j,k)
  inj' := by intro i k; simp

omit [Fintype I] in
@[simp] theorem bunch_apply (e : I × Bool) (j : Fin R) (i : Fin d) :
    bunch I e j i = Sum.inr (e,j,i) := rfl

omit [Fintype I] in
theorem volume (s : Spec) (e : I × Bool) (j : Fin R) (u : Finset (Fin d)) :
    ∑ i ∈ u.map (bunch I e j), (line d R L s).size i = u.card * s.b := by
  simp [line]

theorem distant (a : L.Word s) (hr : 0 < R) :
    (line d R L s).Distant ((d-1)*s.b) := by
  rintro (i|⟨e,j,i⟩)
  · let m : Fin R := ⟨0,hr⟩
    refine ⟨Finset.univ.map (bunch I (d:=d) (i,false) m),?_,?_⟩
    · rw [volume,Finset.card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    refine ⟨by simp,false,?_,?_⟩
    · exact Nat.lt_add_of_pos_right (inside m k false).1
    exact lt_of_lt_of_le (Nat.add_lt_add_left (inside m k false).2 _)
      (after d R (a.order i))
  refine ⟨(Finset.univ.erase i).map (bunch I e j),?_,?_⟩
  · rw [volume,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  intro g hg
  obtain ⟨k,b,rfl⟩ := Finset.mem_map.mp hg
  have ne := (Finset.mem_erase.mp b).1
  refine ⟨by simp [ne],?_⟩
  rcases ne.lt_or_gt with l|l
  · refine ⟨true,?_⟩
    simp only [bunch_apply,Line.l,Line.r,line,offset,Bool.false_eq_true,↓reduceIte]
    omega
  refine ⟨false,?_⟩
  simp only [bunch_apply,Line.l,Line.r,line,offset,Bool.false_eq_true,↓reduceIte]
  omega

end Echo
end Twin
