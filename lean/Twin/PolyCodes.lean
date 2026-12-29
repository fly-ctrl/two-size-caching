import Twin.PolyLocal

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def digits (d i j : ℕ) := (i/d^j)%d

theorem encode_tuple (d : ℕ) (b : 0<d) (r : ℕ) (v : Fin r → ℕ) (h : ∀ j, v j<d) :
    ∃ i, i<d^r ∧ ∀ j, digits d i j.val=v j := by
  induction r with
  | zero => exact ⟨0,by simp,fun j => Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨i,g,k⟩ := ih (fun j => v j.succ) (fun j => h _)
    refine ⟨v 0+d*i,?_,?_⟩
    · rw [pow_succ']
      have c := Nat.mul_le_mul_left d g
      have := h 0
      rw [Nat.mul_succ] at c
      omega
    intro j
    cases j using Fin.cases with
    | zero => simp [digits,Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      rw [← k j,digits,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ b,Nat.div_eq_of_lt (h _),Nat.zero_add]
      rfl

namespace Check
variable {r : ℕ} (L : Check D r) (x : D)
def radix := L.bound x+1
def scale := L.radix x ^ r
def nodes := L.rows x*L.scale x+1
def row (z : ℕ) := (z-1) / L.scale x
def color (z : ℕ) := if z=0 then 0 else L.row x z+1
def answer (z : ℕ) (j : Fin r) := digits (L.radix x) ((z-1)%L.scale x) j.val

theorem radix_pos : 0<L.radix x := Nat.succ_pos _
theorem scale_pos : 0<L.scale x := pow_pos (L.radix_pos x) _

theorem row_lt (i : Fin (L.nodes x)) (g : i.val≠0) : L.row x i.val<L.rows x := by
  apply (Nat.div_lt_iff_lt_mul (L.scale_pos x)).mpr
  have h := i.isLt
  unfold nodes at h
  omega

theorem color_le (i : Fin (L.nodes x)) : L.color x i.val≤L.rows x := by
  unfold color
  split
  · exact Nat.zero_le _
  next h => exact L.row_lt x i h

def bucket (i : Fin (L.nodes x)) : Fin (L.rows x+1) :=
  ⟨L.color x i.val,Nat.lt_succ_of_le (L.color_le x i)⟩

theorem answer_le (z : ℕ) (j : Fin r) : L.answer x z j≤L.bound x :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (L.radix_pos x))

theorem represent (t : Fin (L.rows x)) (v : Fin r → ℕ) (h : ∀ j, v j≤L.bound x) :
    ∃ i : Fin (L.nodes x), i.val≠0 ∧ L.row x i.val=t.val ∧ L.answer x i.val=v := by
  obtain ⟨p,k,y⟩ := encode_tuple _ (L.radix_pos x) r v (fun j => Nat.lt_succ_of_le (h j))
  let q := p+L.scale x*t.val
  have b : q<L.rows x*L.scale x := by
    have m := Nat.mul_le_mul_left (L.scale x) t.isLt
    rw [Nat.mul_succ,Nat.mul_comm _ (L.rows x)] at m
    change p<L.scale x at k
    unfold q
    omega
  refine ⟨⟨q+1,Nat.succ_lt_succ b⟩,Nat.succ_ne_zero _,?_,?_⟩
  · simp only [row,q,Nat.add_sub_cancel,Nat.add_mul_div_left _ _ (L.scale_pos x),
      Nat.div_eq_of_lt (show p<L.scale x from k),Nat.zero_add]
  funext j
  simp only [answer,q,Nat.add_sub_cancel,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show p<L.scale x from k)]
  exact y j
end Check

end
end Twin.Poly
