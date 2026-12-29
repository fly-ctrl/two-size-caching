import Twin.BinaryEmit

namespace Twin.Binary
open Finset Poly
section

variable {D D' : Type} {R : D → Env} {S : D' → Env}

theorem bounded_sum {I : Type} [Fintype I] (k : ℕ) (f : I → ℕ) :
    min k (∑ i, min k (f i)) = min k (∑ i, f i) := by
  by_cases e : ∃ i,k≤f i
  · obtain ⟨i,e⟩ := e
    have a : k≤∑ i,min k (f i) := by
      calc
        k = min k (f i) := (min_eq_left e).symm
        _ ≤ _ := single_le_sum (f:=fun j => min k (f j)) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have b := e.trans (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ _))
    rw [min_eq_left a,min_eq_left b]
  push Not at e
  simp only [min_eq_right (e _).le]

theorem bounded_at (l : List ℕ) (x : Data) (i k : ℕ) :
    min k (∑ j : Fin (cell l i+1), if flag x (span l i+j.val)
      then min k (2^j.val) else 0) = min k (readAt l x i) := by
  rw [readAt,← bounded_sum k (fun j : Fin (cell l i+1) =>
    if flag x (span l i+j.val) then 2^j.val else 0)]
  apply congrArg (min k)
  apply sum_congr rfl
  intro j _
  split <;> simp

variable {v : D → List ℕ} {z : D → Data} {t k : D → ℕ}

theorem read_small (a : Flat R v) (u : Bits R z) (b : Easy R t) (c : Easy R k) :
    Easy R (fun x => min (k x) (readAt (v x) (z x) (t x))) := by
  simp only [← bounded_at]
  apply min_term c
  apply (a.atIndex b).succ.collect
  intro T V p h i e
  exact (u.get h ((h (a.span b)).add e)).ite (clipped (h c) e) (num _ 0)

def restrict (k : ℕ) (l : List ℕ) := l.map (min k)
theorem small (u : Bits R z) (c : Easy R k) :
    Flat R (fun x => restrict (k x) (parse (z x))) := by
  have a := (first u).unpack
  simp only [restrict,parse,numbers,List.map_ofFn]
  apply flat_of a.len
  intro T V p h i e
  exact read_small (a.pull h) ((second u).pull h) e (h c)

end
end Twin.Binary
