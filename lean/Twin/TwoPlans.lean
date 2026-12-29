import Twin.Bars

/-! Expand both signs into separate indivisible jobs with finite identities. -/
namespace Twin.Gap

def lot (n : ℕ) (e : Job) : Net where
  Id := Fin n
  job _ := e
  num := Number.fin n

structure Pair where
  work : Net
  red : work.Pick
  blue : work.Pick

namespace Pair

def copy (e : Job) (z : ℤ) : Pair where
  work := lot z.natAbs e
  red _ := decide (0 < z)
  blue _ := decide (z < 0)

def add (N M : Pair) : Pair where
  work := N.work.plus M.work
  red := Sum.elim N.red M.red
  blue := Sum.elim N.blue M.blue

def test (N : Pair) (f : Job → ℕ) : ℤ := (N.work.eval N.red f:ℤ) - N.work.eval N.blue f

theorem copy_test (e : Job) (z : ℤ) (f : Job → ℕ) :
    (copy e z).test f = f e * z := by
  change ((∑ _i : Fin z.natAbs, if decide (0 < z) then f e else 0 : ℕ) : ℤ) -
    ((∑ _i : Fin z.natAbs, if decide (z < 0) then f e else 0 : ℕ) : ℤ) = _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    decide_eq_true_eq,Nat.cast_mul]
  rcases lt_trichotomy 0 z with h|h|h
  · rw [if_pos h,if_neg (by omega),Int.natCast_natAbs,abs_of_pos h]
    simp [mul_comm]
  · subst z
    simp
  · rw [if_pos h,if_neg (by omega),Int.natCast_natAbs,abs_of_neg h]
    simp [mul_comm]

theorem add_test (N M : Pair) (f : Job → ℕ) :
    (N.add M).test f = N.test f + M.test f := by
  have cut (x : N.work.Pick) (y : M.work.Pick) :
      (N.work.plus M.work).eval (Sum.elim x y) f =
       N.work.eval x f + M.work.eval y f := Net.eval_plus _ _
  unfold test add
  dsimp only
  rw [cut,cut]
  omega

def terms (d p D : ℕ) : Bars → Pair
  | [] => copy ⟨0,2,1,2,d⟩ 0
  | b :: bs => (copy ⟨D*b.1,2,D*(b.1+p),2,d⟩ b.2).add (terms d p D bs)

theorem payoff (d p D : ℕ) (s : Spec) (bs : Bars) :
    (terms d p D bs).test (fun e => s.fee e.d) = (s.fee d:ℤ)*area bs := by
  induction bs with
  | nil => simp [terms,copy_test,area]
  | cons b bs ih =>
    rw [terms,add_test,copy_test,ih]
    change (s.fee d:ℤ) * b.2 + _ = _ * (b.2 + area bs)
    ring

theorem load (d p D : ℕ) (hd : 0 < D) (bs : Bars) (t : ℕ) :
    (terms d p D bs).test (fun e => if e.l ≤ t ∧ t < e.r then e.d else 0) =
      d * level p (t/D) bs := by
  induction bs with
  | nil => simp [terms,copy_test,level]
  | cons b bs ih =>
    rw [terms,add_test,copy_test,ih]
    have e : D*b.1 ≤ t ∧ t < D*(b.1+p) ↔ b.1 ≤ t/D ∧ t/D < b.1+p := by
      rw [Nat.le_div_iff_mul_le hd,Nat.div_lt_iff_lt_mul hd,mul_comm b.1,mul_comm (b.1+p)]
    change ((if D*b.1 ≤ t ∧ t < D*(b.1+p) then d else 0 : ℕ):ℤ) * b.2 + _ =
      _ * ((if b.1 ≤ t / D ∧ t / D < b.1+p then b.2 else 0) + level p (t/D) bs)
    by_cases a : D*b.1 ≤ t ∧ t < D*(b.1+p)
    · rw [if_pos a,if_pos (e.mp a), mul_add]
    simp [a,mt e.mpr a]

structure Straight (N : Net) (s : Spec) (T : ℕ) : Prop where
  good : N.Good s 2 0 T
  posts : ∀ i, (N.job i).i = 2 ∧ (N.job i).j = 2

theorem straight_add {N M : Net} {s : Spec} {T : ℕ}
    (x : Straight N s T) (y : Straight M s T) :
    Straight (N.plus M) s T :=
  ⟨x.good.plus y.good,fun i => by
    cases i with
    | inl i => exact x.posts i
    | inr j => exact y.posts j⟩

theorem regular {d p D H : ℕ} {s : Spec} (bs : Bars) (sz : s.size d) (e : s.time d = D*p)
    (hp : 0 < p) (hD : 0 < D) (h : ∀ b ∈ bs, b.1+p ≤ H) :
    Straight (terms d p D bs).work s (D*H) := by
  induction bs with
  | nil =>
    rw [terms]
    have off : IsEmpty (copy ⟨0,2,1,2,d⟩ 0).work.Id := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨⟨isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩,isEmptyElim⟩
  | cons b bs ih =>
    rw [terms]
    apply straight_add _ (ih (fun u g => h u (List.mem_cons_of_mem b g)))
    have le := Nat.mul_le_mul_left D (h b (List.mem_cons_self ..))
    have lt := Nat.mul_lt_mul_of_pos_left (show b.1 < b.1+p by omega) hD
    refine ⟨⟨fun _ => ⟨Nat.zero_le _,lt,le⟩,fun _ => ⟨le_rfl,le_rfl⟩,fun _ => sz,?_⟩,
      fun _ => ⟨rfl,rfl⟩⟩
    intro i
    change D*(b.1+p)-D*b.1 = s.time d
    rw [e,mul_add,Nat.add_sub_cancel_left]
end Pair
end Twin.Gap
