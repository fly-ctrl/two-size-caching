import Twin.MergeOrder

namespace Twin.Calendar
open Net

def here (e : Job) (t : ℕ) := e.l ≤ t ∧ t ≤ e.r
def on (e : Job) (t : ℕ) := e.l ≤ t ∧ t < e.r
instance (e : Job) (t : ℕ) : Decidable (here e t) := by unfold here; infer_instance

structure Slices (N : Net) (G : ℕ → N.Id → ℕ) : Prop where
  inj : ∀ t, Function.Injective (G t)
  next : ∀ t i j, on (N.job i) t → on (N.job j) t →
    G t i < G t j → G (t+1) i < G (t+1) j

variable {N : Net} {G : ℕ → N.Id → ℕ}

theorem Slices.glue (a : Slices N G) (T : ℕ) :
    ∃ F : N.Id → ℕ, Function.Injective F ∧ ∀ t, t ≤ T → ∀ i j,
    here (N.job i) t → here (N.job j) t → G t i < G t j → F i < F j := by
  induction T with
  | zero =>
    refine ⟨G 0,a.inj 0,fun t h => ?_⟩
    rw [Nat.eq_zero_of_le_zero h]
    exact fun _ _ _ _ => id
  | succ t ih =>
    obtain ⟨F,h,r⟩ := ih
    let A := fun i => (N.job i).l ≤ t
    let B := fun i => here (N.job i) (t+1)
    have sub (i) (l : A i) (b : B i) : on (N.job i) t ∧ here (N.job i) t :=
      ⟨⟨l,b.2⟩,⟨l,le_of_lt b.2⟩⟩
    have cmp (i j) (x : A i) (y : B i) (z : A j) (w : B j) (q : F i < F j) :
        G (t+1) i < G (t+1) j := by
      apply a.next t _ _ (sub i x y).1 (sub j z w).1
      rcases lt_trichotomy (G t i) (G t j) with u|u|u
      · exact u
      · exact (q.ne (congrArg F (a.inj t u))).elim
      exact (asymm q (r t le_rfl j i (sub j z w).2 (sub i x y).2 u)).elim
    obtain ⟨u,f⟩ := Merge.glue (A:=A) (B:=B) h (a.inj (t+1)) cmp
    refine ⟨_,u,?_⟩
    intro v l i j d e p
    by_cases q : v=t+1
    · subst v; exact f _ _ d e p
    exact Merge.keep (r v (by omega) _ _ d e p) (d.1.trans (by omega)) (e.1.trans (by omega))

variable (N)

def day (e : N.Id × Bool) := if e.2 then (N.job e.1).r else (N.job e.1).l
def slot (e : N.Id × Bool) := if e.2 then (N.job e.1).j else (N.job e.1).i
def place (w : ℕ) (e : N.Id × Bool) := (N.splitLine w).atTime e
def pos (t : ℕ) (F : N.Id → ℕ) (i : N.Id) := t*(N.count+1) + F i
def datePos (F : N.Id → ℕ) (e : N.Id × Bool) := pos N (day N e) F e.1

/-- An integer geometric realization of *exactly* the serialized endpoint
order, including all the events tied in their original date and slot. -/
structure Drawing (s : Spec) (w T : ℕ) (P : N.Id × Bool → ℕ) : Prop where
  bound : ∀ e, P e < (T+1)*(N.count+1)
  order : ∀ i j, place N w i < place N w j ↔ P i < P j
  times : ∀ i, P (i,true) = P (i,false) + s.time (N.job i).d * (N.count+1)

variable {N} {s : Spec} {w T : ℕ}

theorem GoodDay (b : N.Good s w 0 T) (e : N.Id × Bool) :
    here (N.job e.1) (day N e) ∧ day N e ≤ T ∧ slot N e ≤ w := by
  have := b.bounds e.1
  have := b.cols e.1
  unfold day slot here; split <;> omega

theorem place_day (b : N.Good s w 0 T) {i j : N.Id × Bool}
    (d : day N i < day N j) : place N w i < place N w j := by
  have g := Rank.radix (b:=slot N j) d (Nat.lt_succ_of_le (GoodDay b i).2.2)
  rw [Nat.succ_eq_add_one] at g
  apply Rank.lt _ _
  dsimp only [tag]
  unfold day slot at g
  split_ifs at g ⊢ <;> omega

theorem draw (b : N.Good s w 0 T) (a : Slices N G)
    (d : ∀ i j, day N i = day N j → place N w i < place N w j →
      G (day N i) i.1 < G (day N i) j.1) :
    ∃ P, Drawing N s w T P := by
  obtain ⟨F,h,r⟩ := a.glue T
  let f := Rank.pos F N.num
  have l (i : N.Id) : f i < N.count+1 := Nat.lt_succ_of_lt (Rank.bound _ _ _)
  have up (i j : N.Id × Bool) (u : place N w i < place N w j) :
      datePos N f i < datePos N f j := by
    rcases lt_trichotomy (day N i) (day N j) with g|g|g
    · exact Rank.radix g (l _)
    · have m := (GoodDay b j).1
      rw [← g] at m
      have lt := r _ (GoodDay b i).2.1 _ _ (GoodDay b i).1 m (d i j g u)
      unfold datePos pos
      rw [g]
      exact Nat.add_lt_add_left (Rank.lt _ _ lt) _
    exact (asymm u (place_day b g)).elim
  refine ⟨datePos N f,fun e => ?_,fun i j => ⟨up _ _,?_⟩,fun i => ?_⟩
  · simpa [datePos,pos] using Rank.radix (b:=0) (show day N e < T+1 from Nat.lt_succ_of_le
      (GoodDay b e).2.1) (l e.1)
  · intro lt
    rcases lt_trichotomy (place N w i) (place N w j) with g|g|g
    · exact g
    · have e : i=j := b.word.unique g
      subst i; exact (lt_irrefl _ lt).elim
    exact (asymm lt (up _ _ g)).elim
  · have e : (N.job i).r = (N.job i).l + s.time (N.job i).d := by
      have := b.bounds i
      have := b.span i
      omega
    simp only [datePos,pos,day,Bool.false_eq_true,↓reduceIte,e,add_mul]
    omega

end Twin.Calendar
