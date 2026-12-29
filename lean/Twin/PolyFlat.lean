import Twin.PolyRounds

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def cell (l : List ℕ) (i : ℕ) := l.getD i 0

theorem cell_get (l : List ℕ) (i : Fin l.length) : cell l i.val = l.get i := by
  simp [cell,List.getD_eq_getElem?_getD]

theorem cell_out (l : List ℕ) (i : ℕ) (h : l.length≤i) : cell l i=0 := by
  simp [cell,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem cell_app (l a : List ℕ) (i : ℕ) :
    cell (l++a) i = if i<l.length then cell l i else cell a (i-l.length) := by
  unfold cell
  split
  · next h => simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  next h => simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_not_gt h)]

theorem cell_of {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : cell (List.ofFn f) i.val = f i := by
  simp [cell,List.getD_eq_getElem?_getD,i.isLt]

theorem cell_sum {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    cell (List.ofFn f) i=∑ j, if j.val=i then f j else 0 := by
  by_cases h : i<n
  · rw [sum_eq_single ⟨i,h⟩]
    · exact (cell_of f ⟨i,h⟩).trans (if_pos rfl).symm
    · exact fun j _ e => if_neg (fun b => e (Fin.ext b))
    simp
  rw [cell_out _ _ (by simpa using le_of_not_gt h)]
  exact (sum_eq_zero fun j _ => if_neg (by omega)).symm

structure Flat (R : D → Env) (a : D → List ℕ) : Prop where
  len : Easy R (fun x => (a x).length)
  get : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃i : T → ℕ⦄, Easy V i → Easy V (fun x => cell (a (p x)) (i x))

variable {a b : D → List ℕ} {n : D → ℕ}
theorem Flat.pull {p : D' → D} (a' : Flat R a) (h : View R S p) :
    Flat S (fun i => a (p i)) :=
  ⟨h a'.len,fun {_ _ _} w {_} e => a'.get (h.thenView w) e⟩
theorem Flat.atIndex (a' : Flat R a) (b : Easy R n) : Easy R (fun x => cell (a x) (n x)) :=
  a'.get (View.id R) b

theorem Flat.app (u : Flat R a) (v : Flat R b) : Flat R (fun x => a x++b x) := by
  refine ⟨(u.len.add v.len).congr fun _ => (List.length_append).symm,?_⟩
  intro T V p h i e
  exact ((e.lt (h u.len)).ite (u.get h e) (v.get h (e.sub (h u.len)))).congr fun _ =>
    (cell_app _ _ _).symm

theorem flat_of {f : ∀ x, Fin (n x) → ℕ} (b : Easy R n) (a : Values R f) :
    Flat R (fun x => List.ofFn (f x)) := by
  refine ⟨b.congr fun _ => List.length_ofFn.symm,?_⟩
  intro T V p h i e
  simp only [cell_sum]
  apply (h b).collect
  intro T' V' q w j k
  exact (k.eq (w e)).ite (a (h.thenView w) j k) (num _ 0)

theorem Easy.single (a : Easy R n) : Flat R (fun x => [n x]) := by
  have u := flat_of (f:=fun x (_ : Fin 1) => n x) (num R 1)
    (fun {_ _ _} w _ _ => w a)
  simpa [List.ofFn_succ] using u

theorem Easy.cons (u : Easy R n) (v : Flat R a) : Flat R (fun x => n x::a x) :=
  u.single.app v

end
end Twin.Poly
