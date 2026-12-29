import Twin.BinaryFragments

namespace Twin.Binary
open Finset Poly
section

variable {D D' : Type} {R : D → Env} {S : D' → Env}

theorem flag_fn {n : ℕ} {v : Fin n → Bool} {i : ℕ} {b : ℕ → Bool}
    (h : ∀ k : Fin n, v k = b k.val) :
    flag (List.ofFn v) i ↔ i<n ∧ b i=true := by
  by_cases p : i<n
  · simp [flag,List.getD_eq_getElem?_getD,p,h]
  simp [flag,List.getD_eq_getElem?_getD,p]

theorem values {v : D → List ℕ} (a : Flat R v) : Bits R (fun x => digits (v x)) := by
  have k := (widths a).pack
  refine ⟨k.len.congr fun _ => (sizes _).symm,?_⟩
  intro T V p h i e
  have b := (k.pull h).ones e
  have d := e.sub (((widths a).pull h).span b)
  apply ((e.lt (h k.len)).and (tested (a.get h b) d)).congr
  intro x
  let y := v (p x)
  let f (j : ℕ) := ones (pack (lengths y)) j
  exact (flag_fn (b:=fun j => (cell y (f j)).testBit (j - span (lengths y) (f j)))
    (v:=fun j : Fin (pack (lengths y)).length =>
      (cell y (f j.val)).testBit (j.val - span (lengths y) (f j.val)))
    (fun _ => rfl)).symm

theorem printed {v : D → List ℕ} (a : Flat R v) : Bits R (fun x => write (v x)) :=
  separate (widths a).pack (values a)

end
end Twin.Binary
