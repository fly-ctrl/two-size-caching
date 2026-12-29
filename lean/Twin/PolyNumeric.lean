import Twin.PolyBits

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def ones (u : Data) (t : ℕ) :=
  ∑ i : Fin u.length, if i.val<t ∧ flag u i.val then 1 else 0
def fields (u : Data) := ones u u.length
def value (u : Data) (k : ℕ) :=
  ∑ i : Fin u.length, if ones u i.val=k ∧ ¬flag u i.val then 1 else 0
def unpack (u : Data) := List.ofFn (fun i : Fin (fields u) => value u i.val)

variable {u : D → Data}
theorem Bits.ones (u' : Bits R u) {t : D → ℕ} (b : Easy R t) :
    Easy R (fun x => Poly.ones (u x) (t x)) := by
  unfold Poly.ones
  apply u'.len.collect
  intro T V p h i e
  exact ((e.lt (h b)).and (u'.get h e)).bit

theorem Bits.fields (a : Bits R u) : Easy R (fun x => Poly.fields (u x)) := a.ones a.len

theorem Bits.value (a : Bits R u) {k : D → ℕ} (b : Easy R k) :
    Easy R (fun x => Poly.value (u x) (k x)) := by
  unfold Poly.value
  apply a.len.collect
  intro T V p h i e
  exact ((((a.pull h).ones e).eq (h b)).and (a.get h e).not).bit

theorem Bits.unpack (a : Bits R u) : Flat R (fun x => Poly.unpack (u x)) :=
  flat_of a.fields (f:=fun x i => Poly.value (u x) i.val)
    (fun {_ _ _} h _ e => (a.pull h).value e)

theorem cons_sum (u : Data) (b : Bool) (v : ℕ → ℕ) :
    (∑ i : Fin (b::u).length, v i.val) = v 0 + ∑ i : Fin u.length, v (i.val+1) :=
  Fin.sum_univ_succ (n:=u.length) (fun i => v i.val)

theorem ones_zero (u : Data) : ones u 0=0 := by simp [ones]
theorem ones_cons (b : Bool) (u : Data) (t : ℕ) :
    ones (b::u) (t+1)=(if b then 1 else 0)+ones u t := by
  unfold ones
  rw [cons_sum u b (fun i => if i<t+1 ∧ flag (b::u) i then 1 else 0)]
  simp [flag_zero,flag_tail]
theorem fields_cons (b : Bool) (u : Data) :
    fields (b::u)=(if b then 1 else 0)+fields u := ones_cons _ _ _

theorem value_one (u : Data) (k : ℕ) : value (true::u) (k+1)=value u k := by
  unfold value
  rw [cons_sum u true (fun i => if ones (true::u) i=k+1 ∧ ¬flag (true::u) i then 1 else 0)]
  simp [flag_zero,flag_tail,ones_cons,Nat.add_comm 1]

theorem value_first (u : Data) : value (true::u) 0=0 := by
  unfold value
  rw [cons_sum u true (fun i => if ones (true::u) i=0 ∧ ¬flag (true::u) i then 1 else 0)]
  simp [flag_zero,flag_tail,ones_cons]

theorem value_zero (u : Data) (k : ℕ) :
    value (false::u) k=(if k=0 then 1 else 0)+value u k := by
  unfold value
  rw [cons_sum u false (fun i => if ones (false::u) i=k ∧ ¬flag (false::u) i then 1 else 0)]
  simp [flag_zero,flag_tail,ones_zero,ones_cons,eq_comm]

end
end Twin.Poly
