import Twin.RelayTransducers

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {F : File} {s : Spec} {b : Bool} {w : ℕ → ℕ}

def mark (F : File) (w : ℕ → ℕ) (t i : ℕ) := w (i+F.n*(t+1))=1
def status (F : File) (w : ℕ → ℕ) : Inventory (Fin F.n) :=
  fun t i => decide (w (i.val+F.n*(t+1))=1)
def address (F : File) (w : ℕ → ℕ) (i : Fin F.n) := w i.val

def packed (F : File) (x : Inventory (Fin F.n)) (d : Fin F.n → ℕ) (j : ℕ) :=
  if h : 0<F.n then
    let i := (⟨j%F.n,Nat.mod_lt _ h⟩ : Fin F.n)
    if j<F.n then min (d i) F.C else (x (j/F.n-1) i).toNat
  else 0

variable (x : Inventory (Fin F.n)) (d : Fin F.n → ℕ)

theorem packed_le (j : ℕ) : packed F x d j≤F.C+1 := by
  unfold packed
  split
  · dsimp
    split
    · omega
    exact (Bool.toNat_le _).trans (Nat.le_add_left 1 _)
  omega

theorem unpack_status : status F (packed F x d)=x := by
  funext t i
  have h := (Nat.zero_le i.val).trans_lt i.isLt
  have y : ¬i.val+F.n*(t+1)<F.n := by rw [Nat.mul_add,Nat.mul_one];omega
  simp only [status,packed,dif_pos h,if_neg y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt i.isLt,zero_add,Nat.add_sub_cancel]
  cases x t i <;> decide

theorem unpack_address (i : Fin F.n) : address F (packed F x d) i=min (d i) F.C := by
  simp only [address,packed,dif_pos ((Nat.zero_le i.val).trans_lt i.isLt),if_pos i.isLt,
    Nat.mod_eq_of_lt i.isLt]

theorem locations (h : F.W.Ok) (e : (F.W.input h).Places b x F.C d) :
    (F.W.input h).Places b x F.C (address F (packed F x d)) := by
  have k (t : Fin F.m) (i : Fin F.n) (a : (F.W.input h).needs b x t i) :
      address F (packed F x d) i=d i := by
    rw [unpack_address,min_eq_left]
    exact (Nat.le_add_right _ _).trans (e.1 t i a).2
  constructor
  · intro t i a
    rw [k t i a]
    exact e.1 t i a
  intro t i j g a o
  rw [k t i a,k t j o]
  exact e.2 t i j g a o

end
end Twin.Relay
