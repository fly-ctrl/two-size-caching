import Twin.Credit

namespace Twin.Calendar
open Net Finset
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (u : ℕ)

def testSize : Row n := fun i => if M = ∅ ∨ i ∈ M then s.a else s.b
def testMult : Row n :=
  fun i => if M = ∅ then s.m else if i ∈ M then s.m-1 else s.h

def atEnd (M : Finset (Fin n)) := if M = ∅ then 0 else 1

def debit :=
  (slab s u (testLen s) (testSize s M) (testMult s M)).plus
    (strip s u (testLen s) (n+1) s.a (atEnd M))

theorem test_tiles (i : Fin n) : Tiled s (testSize s M i) (testLen s) := by
  apply test_tile
  unfold testSize
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem debit_block : Block s n (debit s M u) u (u+testLen s) :=
  parallel_block (slab_block (by have := test_len s;omega) (test_tiles _ _) _)
    ((test_tile s (Or.inl rfl)).street (by omega) le_rfl)

theorem debit_offer (r t : ℕ) : offer (debit s M u) r t = 0 := by
  rw [debit,offer_plus,slab_straight,strip_straight,zero_add]

theorem debit_read (p : (debit s M u).Pick) (C : ℕ) (a : (debit s M u).level p u = C) :
    ∃ Z, Sample s C M Z ∧ ∀ i : Fin n, sums Z i = front (debit s M u) p (i.val+1) u := by
  unfold debit at p a ⊢
  let Z := profile s u (testLen s) (testSize s M) (testMult s M) (p ∘ Sum.inl)
  have b (i : Fin n) : Z i ≤ testSize s M i * testMult s M i :=
    profile_cap (test_tiles _ _) _ _
  have d (i : Fin n) : testSize s M i ∣ Z i := profile_div _ _
  refine ⟨Z,⟨?_,?_,?_⟩,?_⟩
  · intro e
    have z : (strip s u (testLen s) (n+1) s.a (atEnd M)).level (p ∘ Sum.inr) u = 0 := by
      have x := strip_cap (test_tile s (d:=s.a) (Or.inl rfl)) (c:=n+1) (u:=u) (m:=atEnd M)
        (p ∘ Sum.inr)
      have eq : s.a*atEnd M=0 := by simp [atEnd,e]
      exact Nat.eq_zero_of_le_zero (x.trans_eq eq)
    rw [level_plus,slab_level,z,add_zero] at a
    refine ⟨a,fun i => ?_⟩
    simpa only [testSize,testMult,if_pos e,true_or,e,↓reduceIte,s.a_mul_m] using
      And.intro (d i) (b i)
  · intro i f
    have ne : M ≠ ∅ := ne_empty_of_mem f
    have le : Z i ≤ s.a*(s.m-1) := by simpa [testSize,testMult,f,ne] using b i
    have := s.a_short
    omega
  · intro ne i f
    simpa [testSize,ne,f] using d i
  intro i
  rw [front_plus,slab_front,strip_front,if_neg (by omega),add_zero]
  rfl

theorem debit_fit (S : Finset (Fin n)) (i : Fin n) : balance s M S n i ≤ testSize s M i * testMult s M i ∧
      testSize s M i ∣ balance s M S n i := by
    by_cases z : M=∅
    · simpa [testSize,testMult,z] using small_balance s M S n i
    by_cases b : i ∈ M
    · have dl := (small_balance s M S n i).2
      simp only [testSize,testMult,b,z,or_true,↓reduceIte]
      refine ⟨?_,dl⟩
      by_cases d : i ∈ S
      · have a := s.a_short
        simp only [balance,discount,Row.mark,mem_inter,d,b,i.isLt,and_self,↓reduceIte]
        omega
      simp [balance,Row.mark,d]
    simp only [testSize,testMult,z,b,or_self,↓reduceIte,balance,discount,mem_inter,and_false,
      false_and,Nat.sub_zero,s.b_mul_h,Row.mark]
    split
    · exact ⟨le_rfl,Nat.dvd_lcm_right _ _⟩
    exact ⟨Nat.zero_le _,dvd_zero _⟩

theorem debit_route (S : Finset (Fin n)) (ok : (S ∩ M).card ≤ 1) :
    Route (debit s M u) (S.card*s.L) u (u+testLen s)
      (Row.pre (Row.mark s S)) (bill s M S n) := by
  have c := debit_fit s M S
  have g : credit s M S n ≤ s.a*atEnd M ∧ s.a ∣ credit s M S n := by
    by_cases z : M = ∅
    · simp [z,credit,discount]
    rcases small_credit s M S n ok with h|h <;> simp [atEnd,z,h]
  have main := slab_route (test_tiles s M) u (M:=testMult s M) (V:=balance s M S n)
    (fun i => (c i).1) (fun i => (c i).2)
  have tip := (test_tile s (d:=s.a) (Or.inl rfl)).amount (c:=n+1) (m:=atEnd M) (by omega)
    u g.1 g.2
  have both := main.parallel tip
  rw [total] at both
  exact both.adapt (bill_le s M S) le_rfl

end Twin.Calendar
