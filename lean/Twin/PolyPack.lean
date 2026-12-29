import Twin.PolyNumeric

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def block (k : ℕ) (u : Data) := List.replicate k false ++ true :: u
def pack : List ℕ → Data
  | [] => []
  | k :: a => block k (pack a)

theorem block_zero (u : Data) : block 0 u=true::u := rfl
theorem block_succ (u : Data) (k : ℕ) : block (k+1) u=false::block k u := by
  simp only [block,List.replicate_succ,List.cons_append]

theorem fields_block (u : Data) (k : ℕ) : fields (block k u)=1+fields u := by
  induction k with
  | zero => rw [block_zero,fields_cons]; rfl
  | succ k ih => simp [block_succ,fields_cons,ih]

theorem value_block (u : Data) (k : ℕ) :
    value (block k u) 0=k ∧ ∀ i, value (block k u) (i+1)=value u i := by
  induction k with
  | zero => exact ⟨value_first _,value_one _⟩
  | succ k ih =>
    rw [block_succ]
    simp [value_zero,ih.1,ih.2,Nat.add_comm]

theorem fields_pack (a : List ℕ) : fields (pack a)=a.length := by
  induction a with
  | nil => simp [pack,fields,ones]
  | cons k a ih => simp [pack,fields_block,ih,Nat.add_comm]

theorem value_pack (a : List ℕ) (i : ℕ) : value (pack a) i=cell a i := by
  induction a generalizing i with
  | nil => simp [pack,value,cell]
  | cons k a ih =>
    rw [pack]
    cases i with
    | zero => exact (value_block _ _).1
    | succ i => rw [(value_block _ _).2,ih]; simp [cell,List.getD_eq_getElem?_getD]

theorem unpack_pack (a : List ℕ) : unpack (pack a)=a := by
  apply List.ext_getElem
  · simp [unpack,fields_pack]
  intro i h g
  simp only [unpack,List.getElem_ofFn,value_pack]
  exact cell_get a ⟨i,g⟩

def span (a : List ℕ) (t : ℕ) :=
  ∑ i : Fin a.length, if i.val<t then cell a i.val+1 else 0

theorem span_zero (a : List ℕ) : span a 0=0 := by simp [span]
theorem span_cons (a : List ℕ) (t k : ℕ) :
    span (k::a) (t+1) = k+1+span a t := by
  unfold span
  simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Nat.zero_lt_succ,Nat.succ_lt_succ_iff,↓reduceIte]
  simp [cell,List.getD_eq_getElem?_getD]

theorem pack_len (a : List ℕ) : (pack a).length=span a a.length := by
  induction a with
  | nil => simp [pack,span_zero]
  | cons k a ih =>
    simp only [pack,block,List.length_append,List.length_replicate,List.length_cons,
      span_cons,ih]
    omega

theorem flag_block (u : Data) (k t : ℕ) :
    flag (block k u) t ↔ t=k ∨ ∃ j, t=k+1+j ∧ flag u j := by
  induction k generalizing t with
  | zero =>
    rw [block_zero]
    cases t with
    | zero => simp [flag_zero]
    | succ t => simp [flag_tail,Nat.add_comm 1]
  | succ k ih =>
    rw [block_succ]
    cases t with
    | zero => simp [flag_zero]; intros; omega
    | succ t =>
      rw [flag_tail,ih]
      apply or_congr
      · omega
      apply exists_congr
      intro i
      exact and_congr_left' (by omega)

theorem flag_pack (a : List ℕ) (t : ℕ) :
    flag (pack a) t ↔ ∃ i : Fin a.length, t=span a i.val+cell a i.val := by
  induction a generalizing t with
  | nil => simp [pack,flag,List.getD_eq_getElem?_getD]
  | cons k a ih =>
    simp only [pack,flag_block,List.length_cons,Fin.exists_fin_succ,Fin.val_zero,
      Fin.val_succ,span_zero,span_cons,ih]
    have g (i : ℕ) : cell (k::a) (i+1)=cell a i := by
      simp [cell,List.getD_eq_getElem?_getD]
    simp only [g,show cell (k::a) 0=k from rfl,Nat.zero_add,Nat.add_assoc]
    constructor
    · rintro (b|⟨y,b,i,e⟩)
      · exact .inl b
      exact .inr ⟨i,by omega⟩
    rintro (b|⟨i,e⟩)
    · exact .inl b
    exact .inr ⟨_,e,i,rfl⟩

end
end Twin.Poly
