import Twin.Reuse

namespace Twin.Calendar
open Net Finset

variable {n : ℕ} (s : Spec) (u w : ℕ)

def restMax (s : Spec) (n : ℕ) := n*(s.h*pause s)
def trialMax (s : Spec) (n : ℕ) := n*((s.m+s.h)*testLen s) + testLen s
def shiftMax (s : Spec) (n : ℕ) := n*(s.m*s.x)+1 + (n*(s.m*holdLen s)+holdLen s)
def testMax (s : Spec) (n : ℕ) := restMax s n + (trialMax s n + n*shiftMax s n)
def daysMax (s : Spec) (n m : ℕ) := 3*pause s + m*(pause s + testLen s + n*segment s)
def countMax (s : Spec) (n m : ℕ) :=
  3*restMax s n + m*testMax s n + (n+1)*(daysMax s n m+1)*2

theorem slab_le (D Q : Row n) (c : ℕ) (h : ∀ i, Q i ≤ c) :
    (slab s u w D Q).count ≤ n*(c*w) := by
  rw [slab_count]
  apply le_trans (b:=∑ _i : Fin n, c*w)
  · exact sum_le_sum (fun i _ => Nat.mul_le_mul (h i) (Nat.div_le_self _ _))
  simp

theorem rest_le (n : ℕ) : (rest s n u).count ≤ restMax s n :=
  slab_le _ _ _ _ _ _ (fun _ => le_rfl)

theorem plain_le (n : ℕ) : (plain s n u w).count ≤ n*(s.m*w) :=
  slab_le _ _ _ _ _ _ (fun _ => le_rfl)

theorem debit_le (M : Finset (Fin n)) :
    (debit s M u).count ≤ trialMax s n := by
  rw [debit,count_plus,strip_count]
  apply Nat.add_le_add
  · exact slab_le _ _ _ _ _ _ (by intro i; unfold testMult;split_ifs <;> omega)
  have : atEnd M ≤ 1 := by unfold atEnd;split <;> omega
  exact (Nat.mul_le_mul this (Nat.div_le_self _ _)).trans_eq (one_mul _)

theorem transfer_le (n r : ℕ) : (transfer s n r u).count ≤ shiftMax s n := by
  rw [transfer,moving,holding,count_plus,count_plus,count_plus,shuttle_count,strip_count,one_mul]
  exact Nat.add_le_add (Nat.add_le_add_right (plain_le _ _ _ _) _)
    (Nat.add_le_add (plain_le _ _ _ _) (Nat.div_le_self _ _))

theorem stairs_le (M : Finset (Fin n)) (q : ℕ) :
    (stair s M u q).count ≤ trialMax s n + q*shiftMax s n := by
  induction q with
  | zero => simpa [stair] using debit_le s u M
  | succ q ih =>
    rw [stair,count_plus,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add ih (transfer_le _ _ _ _)

theorem schedule_le (A : Tests n) :
    (build s u A).count ≤ restMax s n + A.length*testMax s n := by
  induction A generalizing u with
  | nil => simpa [build] using rest_le s u n
  | cons m A ih =>
    rw [build,count_plus,List.length_cons,Nat.succ_mul,← add_assoc,add_comm _ (testMax s n)]
    apply Nat.add_le_add _ (ih _)
    rw [cycle,count_plus]
    exact Nat.add_le_add (rest_le _ _ _) ((stairs_le _ _ _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (hops_le m)) _))

theorem dates_le (A : Tests n) :
    dates s u A ≤ u+pause s + A.length*(pause s + testLen s + n*segment s) := by
  induction A generalizing u with
  | nil => simp [dates]
  | cons m A ih =>
    rw [dates,List.length_cons,Nat.succ_mul]
    apply (ih _).trans
    unfold nextDate doneAt
    have := Nat.mul_le_mul_right (segment s) (hops_le m)
    omega

variable {m : ℕ} {A : Tests n}

theorem time_size (d : A.length ≤ m) : length s A ≤ daysMax s n m := by
  have x := (dates_le s (start s) A).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ d) _)
  unfold start at x
  unfold length finish start daysMax
  omega

theorem jobs_size (d : A.length ≤ m) : (net s A).count ≤ countMax s n m := by
  rw [net,cover,count_plus,tags_count,base,count_plus,count_plus]
  apply Nat.add_le_add
  · have x := (schedule_le s (start s) A).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ d) _)
    have := rest_le s 0 n
    have := rest_le s (finish s A) n
    omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.add_le_add_right (time_size s d) _)))

theorem wire_sizes (k : ℕ) (d : A.length ≤ m) :
    (wire s A).sizes.length = (net s A).count ∧
    (wire s A).trace.length = 2*(net s A).count ∧
    (wire s A).trace.length ≤ 2*countMax s n m ∧
    target s A k ≤ daysMax s n m * k * s.h * s.cb ∧
    budget s A k ≤ 2*(countMax s n m * (s.ca+s.cb)) := by
  have j := jobs_size s d
  have t := time_size s d
  rw [wire,(net_good s A).emit_eq]
  simp only [Wire.encode,List.length_ofFn]
  change (net s A).count=(net s A).count ∧ (net s A).count*2=2*(net s A).count ∧
    (net s A).count*2 ≤ _ ∧ _
  refine ⟨rfl,mul_comm _ _,by omega,?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans t)))
  exact (Reduction.all_bound s _ _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ j))

end Twin.Calendar
