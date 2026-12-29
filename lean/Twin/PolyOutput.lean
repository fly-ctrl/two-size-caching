import Twin.PolyPack

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {a : D → List ℕ}
theorem Flat.span (u : Flat R a) {t : D → ℕ} (h : Easy R t) :
    Easy R (fun x => Poly.span (a x) (t x)) := by
  unfold Poly.span
  apply u.len.collect
  intro T V p v i e
  exact (e.lt (v h)).ite (u.get v e).succ (num _ 0)

theorem Flat.pack (u : Flat R a) : Bits R (fun x => Poly.pack (a x)) := by
  refine ⟨(u.span u.len).congr fun _ => (pack_len _).symm,?_⟩
  intro T V p v t m
  simp only [flag_pack]
  apply (v u.len).any
  intro T' V' q w i e
  have b := u.pull (v.thenView w)
  exact (w m).eq ((b.span e).add (b.atIndex e))

structure Program where
  size : Term
  digit : Term

def Program.emit (P : Program) (u : Data) :=
  List.ofFn (fun i : Fin (P.size.val (tape u)) =>
    decide (P.digit.val ((tape u).push i.val)=0))
def Program.work (P : Program) (u : Data) :=
  P.size.cost (tape u) + ∑ i : Fin (P.size.val (tape u)), P.digit.cost ((tape u).push i.val)

theorem Program.time (P : Program) : ∃ d : ℕ, ∀ u : Data,
    (P.emit u).length ≤ P.work u ∧ P.work u ≤ (u.length+3)^d := by
  obtain ⟨d,h⟩ := (Term.loop P.size P.digit).polynomial
  refine ⟨d,fun u => ?_⟩
  simp only [emit,work,List.length_ofFn]
  have a := (h _ _ (small u)).2
  rw [Term.cost] at a
  have b := P.size.le_cost (tape u)
  exact ⟨le_trans b (Nat.le_add_right _ _),le_trans (Nat.le_add_left _ _) a⟩

theorem programs {a : Data → Data} (u : Bits tape a) : ∃ P : Program, P.emit=a := by
  obtain ⟨n,h⟩ := u.len
  obtain ⟨k,f⟩ := u.get (down tape (fun x => n.val (tape x)))
     (index tape (fun x => n.val (tape x)))
  refine ⟨⟨n,k⟩,?_⟩
  funext x
  apply List.ext_getElem
  · simp only [Program.emit,List.length_ofFn,h]
  intro i hi g
  simp only [Program.emit,List.getElem_ofFn]
  have l : i < n.val (tape x) := by rw [h]; exact g
  have c := f ⟨x,⟨i,l⟩⟩
  change k.val ((tape x).push i)=0 ↔ flag (a x) i at c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,c,flag,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem g,Option.getD_some]

abbrev Language := Data → Prop

def ManyOne (A B : Language) : Prop :=
  ∃ P : Program, ∃ d : ℕ, ∀ x, (P.emit x).length ≤ P.work x ∧
    P.work x ≤ (x.length+3)^d ∧ (A x ↔ B (P.emit x))

theorem reduce {A B : Language} {f : Data → Data} (u : Bits tape f)
    (v : ∀ x, A x ↔ B (f x)) : ManyOne A B := by
  obtain ⟨P,e⟩ := programs u
  obtain ⟨d,g⟩ := P.time
  exact ⟨P,d,fun x => ⟨(g x).1,(g x).2,by rw [e]; exact v x⟩⟩

end
end Twin.Poly

