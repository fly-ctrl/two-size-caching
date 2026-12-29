import Twin.Board

/-!
For a whole-job optimum of the real LP, directly produce nonnegative
integer row prices. No strong-duality or integrality premise is used.
-/
namespace Twin.Board
noncomputable section
variable {I : Type} [Fintype I] {T : ℕ}
variable (B : Board I T) (s : Spec) (P : I → Bool)

def flag (i : Fin (T+1)) (t : ℕ) : ℝ := if i.val ≤ t then 1 else 0

def move (u v : Fin (T+1)) (w : ℤ) :=
  ∃ x : I → ℝ, sign P x ∧ B.gain s x = w ∧
    ∀ t, B.tight P t → B.total x t ≤ flag u t - flag v t

def arc (u v : Fin (T+1)) (w : ℤ) :=
  B.move s P u v w ∧ w ≤ (s.x+s.y:ℕ)

def Clock (f : Fin (T+1) → ℕ) :=
  Monotone f ∧
  (∀ u v : Fin (T+1), u < v → f u < f v →
      ∃ t, u.val ≤ t ∧ t < v.val ∧ B.tight P t) ∧
  (∀ i, if P i then f (B.r i) ≤ f (B.l i) + s.time (B.d i)
         else f (B.l i) + s.time (B.d i) ≤ f (B.r i))

theorem idle (u v : Fin (T+1)) (h : ∀ t, B.tight P t → v.val ≤ t → u.val ≤ t) :
    B.arc s P u v 0 := by
  refine ⟨⟨fun _ => 0,?_,by simp [gain],?_⟩,by omega⟩
  · intro i
    split <;> rfl
  · intro t a
    simp only [total,ite_self,Finset.sum_const_zero]
    specialize h t a
    unfold flag
    split_ifs <;> norm_num
    all_goals grind

theorem closure (sizes : ∀ i, s.size (B.d i)) (h : B.best s P) :
    Diff.Closure (B.arc s P) (B.move s P) where
  same u := (B.idle s P u u (fun _ _ => id)).1
  step p := p.1
  join := by
    rintro i j k x y ⟨a,sa,ga,ta⟩ ⟨b,sb,gb,tb⟩
    refine ⟨fun z => a z + 1*b z,?_,?_,?_⟩
    · intro z
      specialize sa z
      specialize sb z
      split_ifs at * <;> linarith
    · rw [gain_linear,ga,gb,Int.cast_add,one_mul]
    · intro t q
      rw [B.linear]
      linarith [ta t q,tb t q]
  loop := by
    rintro i w ⟨a,f,g,r⟩
    have z := B.no_gain (fun j => s.pos (sizes j)) h a f (fun t q => by
      simpa using r t q)
    rw [g,Int.cast_nonpos] at z
    exact z

theorem take (i : I) (h : P i = false) :
    B.arc s P (B.l i) (B.r i) (s.time (B.d i)) := by
  classical
  refine ⟨⟨fun j => if j = i then 1 else 0,?_,?_,?_⟩,by unfold Spec.time; split <;> omega⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [h]
    · simp [e]
  · simp [gain,ite_mul]
  · intro t _
    rw [total,Finset.sum_eq_single i]
    · have e := B.forward i
      simp only [↓reduceIte, flag, onRow]
      split_ifs <;> norm_num
      all_goals grind
    · intro j _ e
      simp [e]
    · simp

theorem drop (i : I) (h : P i = true) :
    B.arc s P (B.r i) (B.l i) (-(s.time (B.d i):ℤ)) := by
  classical
  refine ⟨⟨fun j => if j = i then -1 else 0,?_,?_,?_⟩,by omega⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [h]
    · simp [e]
  · simp [gain,ite_mul]
  · intro t _
    rw [total,Finset.sum_eq_single i]
    · have e := B.forward i
      simp only [↓reduceIte, flag, onRow]
      split_ifs <;> norm_num
      all_goals grind
    · intro j _ e
      simp [e]
    · simp

theorem clock (sizes : ∀ i, s.size (B.d i)) (h : B.best s P) :
    ∃ f, B.Clock s P f := by
  obtain ⟨f,_,u⟩ := Diff.potentials (B.closure s P sizes h) (s.x+s.y) (fun _ _ _ a => a.2)
  refine ⟨f,?_,?_,?_⟩
  · intro i j a
    have := u i j 0 (B.idle s P i j (fun _ _ r => le_trans a r))
    omega
  · intro i j _ e
    by_contra! b
    have := u j i 0 (B.idle s P j i (fun t q a => le_of_not_gt fun d => b t a d q))
    omega
  · intro i
    cases h' : P i
    · have := u _ _ _ (B.take s P i h')
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · have := u _ _ _ (B.drop s P i h')
      simp only [↓reduceIte]
      omega

end
end Twin.Board
