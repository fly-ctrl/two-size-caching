import Twin.PolyGrid

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Grid
variable (G : Grid D) (x : D) (p : Fin (G.width x) → Bool)

def cost (t : ℕ) (i : Fin (G.width x)) := G.term x t i.val (p i)
def record (t i : ℕ) := Row.pre (G.cost x p t) i
def witness (k : ℕ) :=
  if h : k < G.width x then (p ⟨k,h⟩).toNat else
    let r := k-G.width x
    let t := r / G.stride x
    if t<G.slots x+1 then G.record x p t (r%G.stride x) else 0

theorem record_le (t : Fin (G.slots x+1)) (i : ℕ) :
    G.record x p t.val i ≤ G.bound x := by
  apply (Row.pre_le _ _).trans
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (single_le_sum (f:=fun t : Fin (G.slots x+1) =>
    ∑ i : Fin (G.width x), (G.term x t.val i.val true + G.term x t.val i.val false))
    (fun _ _ => Nat.zero_le _) (mem_univ t))
  apply sum_le_sum
  intro j _
  unfold cost
  cases p j
  · exact Nat.le_add_left _ _
  exact Nat.le_add_right _ _

theorem witness_le (k : ℕ) : G.witness x p k≤G.bound x := by
  unfold witness
  split
  · exact le_trans (Bool.toNat_le _) (Nat.le_add_right _ _)
  simp only
  split
  · next h => exact G.record_le x p ⟨_,h⟩ _
  exact Nat.zero_le _

theorem witness_bit (i : Fin (G.width x)) : decide (G.witness x p i.val=1)=p i := by
  rw [witness,dif_pos i.isLt]
  simp

theorem witness_top (t : Fin (G.slots x+1)) (i : Fin (G.stride x)) :
    G.witness x p (G.top x t.val i.val)=G.record x p t.val i.val := by
  unfold top witness
  rw [dif_neg (not_lt.mpr (Nat.le_add_right _ _))]
  simp only [Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ (G.pos x),
    Nat.div_eq_of_lt i.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    t.isLt,↓reduceIte]

theorem supply (h : G.legal x) (a : ∀ t : Fin (G.slots x+1), G.test x p t.val) :
    G.checker.good x (G.witness x p) := by
  apply (G.good x _).mpr
  refine ⟨G.witness_le x p,?_⟩
  intro t i
  obtain ⟨b,c,d⟩ := G.loc_eq x t.val i.val
  simp only [query,Function.comp_apply,b,c,d,G.witness_top x p t i]
  refine ⟨h,?_,?_,?_⟩
  · intro e
    rw [e,record,Row.pre_zero]
  · intro e
    rw [G.witness_top x p t ⟨_,Nat.succ_lt_succ e⟩,G.witness_bit x p ⟨_,e⟩]
    exact Row.pre_step _ ⟨_,e⟩
  intro e
  rw [e,record,Row.pre_all]
  exact a t
end Grid

end
end Twin.Poly

