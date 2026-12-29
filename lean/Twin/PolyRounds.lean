import Twin.PolyMatrix

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Sequence Reduction
theorem repeat_get {n : ℕ} (A : Tests n) (ha : 0<A.length)
    (r i : ℕ) (hi : i<(copies A r).length) :
    (copies A r)[i] = A[i % A.length]'(Nat.mod_lt _ ha) := by
  induction r generalizing i with
  | zero => simp [copies] at hi
  | succ r ih =>
    simp only [copies,List.length_append] at hi
    simp only [copies]
    by_cases b : i<A.length
    · rw [List.getElem_append_left b]
      simp [Nat.mod_eq_of_lt b]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left,Nat.add_mod_left,ih]

variable (s : Spec) {n k : D → ℕ} {G : ∀ x, Graph (n x)}

theorem Matrix.trials (a : Matrix R G) (b : Easy R k) :
    Easy R (fun x => Reduction.trials s (G x) (k x)) :=
  (((a.size.mul b).mul (num _ s.h)).succ).mul a.card.succ

theorem Matrix.target (a : Matrix R G) (b : Easy R k) :
    Easy R (fun x => Reduction.target s (G x) (k x)) :=
  b.mul ((num _ (s.h*s.cb)).add ((a.trials s b).mul (num _ (s.m*s.ca+2*s.h*s.cb))))

theorem Matrix.script (a : Matrix R G) (b : Easy R k) :
    Script R (n:=n) (fun x => tests s (G x) (k x)) := by
  refine ⟨(a.trials s b).congr (fun _ => (tests_len _ _ _).symm),?_⟩
  intro T V p h i d T' V' q w j e
  have c := a.pull (h.thenView w)
  have f := c.card.succ.congr (g:=fun x => (G (p (q x))).agenda.length)
    fun _ => (Graph.agenda_len _).symm
  apply (c.agenda (w:=j) ((w d).mod f) e).congr
  intro x
  have pos : 0 < (G (p (q x))).agenda.length := by rw [Graph.agenda_len]; omega
  let r := rounds s (n (p (q x))) (k (p (q x)))
  have g := repeat_get _ pos r _ (i (q x)).isLt
  exact (agenda_at _ ⟨_,Nat.mod_lt (i (q x)).val pos⟩ (j x)).symm.trans
    (iff_of_eq (congrArg (j x ∈ ·) g.symm))

theorem Matrix.net (a : Matrix R G) (b : Easy R k) :
    Reads R (fun x => Reduction.net s (G x) (k x)) :=
  (a.script s b).build s a.size (num _ 0)

end
end Twin.Poly
