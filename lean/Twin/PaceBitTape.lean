import Twin.PaceRig

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

def integer (w : Tape) (n : ℕ) := ∑ j ∈ range n, 2^j*(w j).toNat
theorem blank (n : ℕ) : integer (fun _ => false) n=0 := by simp [integer]
theorem digit (w : Tape) (n : ℕ) :
    integer w (n+1)=(w 0).toNat+2*integer (fun i => w (i+1)) n := by
  rw [integer,sum_range_succ',integer,Finset.mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',Nat.mul_assoc]
theorem pair (w : Tape) (n : ℕ) :
    integer w (n+1) % 2=(w 0).toNat ∧
    integer w (n+1) / 2=integer (fun i => w (i+1)) n := by
  have e : (w 0).toNat<2 := Nat.lt_succ_of_le (Bool.toNat_le _)
  rw [digit]
  exact ⟨head_push e _,tail_push e _⟩

theorem small_word (w : Tape) (n : ℕ) : integer w n<2^n := by
  induction n generalizing w with
  | zero => simp [integer]
  | succ n ih =>
    rw [digit,pow_succ']
    exact push_lt (Nat.lt_succ_of_le (Bool.toNat_le _)) (ih _)

theorem read_word (w : Tape) {n i : ℕ} (e : i<n) :
    integer w n / 2^i % 2 = (w i).toNat := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simpa using (pair w n).1
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,(pair w n).2]
      exact ih _ (Nat.lt_of_succ_lt_succ e)

theorem change_word (w : Tape) {n i : ℕ} (e : i<n) (b : Bool) :
    integer (mark w i b) n + 2^i*(w i).toNat = integer w n + 2^i*b.toNat := by
  have occ (a : Bool) : (∑ j ∈ range n, if j=i then 2^j*a.toNat else 0)=2^i*a.toNat := by
    simp only [sum_ite_eq',mem_range,if_pos e]
  rw [integer,integer,←occ (w i),←occ b,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases y : j=i
  · subst j
    simp [mark,add_comm]
  simp [mark,y]

def addr (h i j : ℕ) := j+h*i
theorem div_addr {h j : ℕ} (e : j<h) (i : ℕ) : addr h i j / h = i := tail_push e _
theorem mod_addr {h j : ℕ} (e : j<h) (i : ℕ) : addr h i j % h = j := head_push e _
theorem recover (h p : ℕ) : addr h (p/h) (p%h) = p := Nat.mod_add_div _ _
theorem split_addr {h i j p : ℕ} (e : j<h) :
    addr h i j=p ↔ i=p/h ∧ j=p%h := by
  constructor
  · rintro rfl
    exact ⟨(div_addr e _).symm,(mod_addr e _).symm⟩
  rintro ⟨rfl,rfl⟩
  exact recover _ _

end Desk

end
end Twin.Pace

