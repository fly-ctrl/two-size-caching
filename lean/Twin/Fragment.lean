import Twin.Readout

namespace Twin.Calendar
open Net

structure Block (s : Spec) (n : ℕ) (N : Net) (u v : ℕ) : Prop where
  good : N.Good s (width n) u v
  street : ∀ i, Street n (N.job i)
  pos : u < v

variable {s : Spec} {n w C u v z t : ℕ} {N M : Net} {H : ℕ → Log}

theorem Block.join (a : Block s n N u v) (b : Block s n M v z) :
    Block s n (N.plus M) u z := by
  refine ⟨a.good.join b.good a.pos.le b.pos.le,?_,a.pos.trans b.pos⟩
  rintro (i|i)
  · exact a.street i
  exact b.street i

@[simp] theorem offer_plus (N M : Net) (r t : ℕ) :
    offer (N.plus M) r t = offer N r t + offer M r t := by
  unfold offer landed
  rw [eval_plus]; rfl

theorem no_land (a : N.Good s w u v) (r : ℕ) (d : t ≤ u ∨ v < t) :
    offer N r t = 0 := by
  unfold offer landed
  apply eval_zero
  intro i
  have := a.bounds i
  apply if_neg
  omega

theorem no_front (a : N.Good s w u v) (p : N.Pick) (r : ℕ) (d : t < u ∨ v ≤ t) :
    front N p r t = 0 :=
  Nat.eq_zero_of_le_zero ((front_top p r t).trans_eq (a.off p t d))

variable {l h : ℕ} {p : N.Pick} {y : M.Pick}

theorem Observed.slice (a : Observed s n C N p H l h)
    (ll : l ≤ u) (hh : v ≤ h)
    (ofr : ∀ r t, u < t → t ≤ v → offer N r t = offer M r t)
    (lv : ∀ t, u ≤ t → t < v → N.level p t = M.level y t)
    (fr : ∀ r t, u ≤ t → t < v → front N p r t = front M y r t) :
    Observed s n C M y H u v := by
  have hy := s.hy
  constructor
  · intro r i j t g f zero
    apply a.plain r i j t (by omega) (by omega)
    intro d e k
    rw [ofr r d (by omega) (by omega)]
    exact zero d e k
  · intro r i j t g f
    rw [← ofr r t (by omega) f.le]
    exact a.reset r i j t (by omega) (by omega)
  · exact a.div
  · exact fun r t g f => a.top r t (ll.trans g) (f.trans_le hh)
  · exact a.zero
  · intro r t g f dv
    apply a.quant r t (ll.trans g) (f.trans_le hh)
    rw [fr _ t g f]
    exact dv
  · intro t g f d
    obtain ⟨x,b⟩ := a.clean t (ll.trans g) (f.trans_le hh) d
    rw [← lv t g f]
    exact ⟨x,fun r => (b r).trans (fr r t g f)⟩

variable {q : (N.plus M).Pick}

theorem Observed.first (x : Observed s n C (N.plus M) q H l h)
    (a : M.Good s w v z) (ll : l ≤ u) (hh : v ≤ h) :
    Observed s n C N (q ∘ Sum.inl) H u v := by
  apply x.slice ll hh
  · intro r t _ ht
    simp [no_land a r (.inl ht)]
  · intro t _ ht
    rw [level_plus,a.off _ t (.inl ht),add_zero]
  intro r t _ ht
  rw [front_plus,no_front a _ _ (.inl ht),add_zero]

theorem Observed.last (x : Observed s n C (N.plus M) q H l h)
    (a : N.Good s w z u) (ll : l ≤ u) (hh : v ≤ h) :
    Observed s n C M (q ∘ Sum.inr) H u v := by
  apply x.slice ll hh
  · intro r t ht _
    simp [no_land a r (.inr ht)]
  · intro t ht _
    rw [level_plus,a.off _ t (.inr ht),zero_add]
  intro r t ht _
  rw [front_plus,no_front a _ _ (.inr ht),zero_add]

end Twin.Calendar
