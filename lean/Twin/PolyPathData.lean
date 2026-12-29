import Twin.PolyFile

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Line

variable {I J : Type} [Fintype I] [Fintype J] {s : Spec} {L : Line I} {U : Line J}

structure Match (L : Line I) (U : Line J) (p : I ≃ J) : Prop where
  size : ∀ i, U.size (p i)=L.size i
  slot : ∀ i b, U.atTime (p i,b)=L.atTime (i,b)

variable {p : I ≃ J}

theorem Match.word (a : Match L U p) (h : L.Word s) : U.Word s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := p.surjective x
    rw [unL,unR,a.slot,a.slot]
    exact h.order i
  · rintro ⟨x,b⟩
    obtain ⟨i,rfl⟩ := p.surjective x
    rw [a.slot,length,← Fintype.card_congr p]
    exact h.bound _
  · rintro ⟨x,b⟩ ⟨y,c⟩ e
    obtain ⟨i,rfl⟩ := p.surjective x
    obtain ⟨j,rfl⟩ := p.surjective y
    rw [a.slot,a.slot] at e
    exact congrArg (Prod.map p id) (h.unique e)
  intro x
  obtain ⟨i,rfl⟩ := p.surjective x
  rw [a.size]
  exact h.sizes _

theorem Match.map (a : Match L U p) (C Z : ℕ) :
    L.PathYes s C Z → U.PathYes s C Z := by
  rintro ⟨q,h,g⟩
  refine ⟨fun i => q (p.symm i),?_,?_⟩
  · intro t
    apply le_trans _ (h t)
    simp only [useAt]
    rw [← p.sum_comp]
    simp only [Equiv.symm_apply_apply,a.size,active,unL,unR,a.slot]
    exact le_rfl
  refine g.trans ?_
  simp only [Line.value]
  conv_rhs => rw [← p.sum_comp]
  simp only [Equiv.symm_apply_apply,a.size,le_refl]

omit [Fintype I] [Fintype J] in
theorem Match.symm (a : Match L U p) : Match U L p.symm := by
  constructor
  · intro j
    rw [← a.size,Equiv.apply_symm_apply]
  intro j b
  rw [← a.slot,Equiv.apply_symm_apply]

def catalog (d : Number I) (L : Line I) : Wire :=
  ⟨List.ofFn (fun i => L.size (d.bij.symm i)),
    List.ofFn (fun i => L.l (d.bij.symm i)) ++ List.ofFn (fun i => L.r (d.bij.symm i))⟩

def sheet (d : Number I) (L : Line I) (C Z : ℕ) : File := ⟨catalog d L,C,Z⟩

theorem table (d : Number I) (L : Line I) (C Z : ℕ) :
    ∃ p : I ≃ Fin (sheet d L C Z).n, Match L (sheet d L C Z).line p := by
  have h : Fintype.card I=(sheet d L C Z).n := by simp [sheet,File.n,catalog]
  let p := d.bij.trans (finCongr h)
  refine ⟨p,?_,?_⟩
  · intro i
    change (sheet d L C Z).W.sizes.get (p i)=_
    refine (cell_get _ (p i)).symm.trans ?_
    change cell (List.ofFn (fun j => L.size (d.bij.symm j))) (d.bij i).val=_
    rw [cell_of,Equiv.symm_apply_apply]
  intro i b
  change cell ((List.ofFn fun j => L.l (d.bij.symm j)) ++
      (List.ofFn fun j => L.r (d.bij.symm j)))
    (if b then (sheet d L C Z).n+(d.bij i).val else (d.bij i).val)=_
  rw [cell_app,← h,List.length_ofFn]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,(d.bij i).isLt,cell_of,Equiv.symm_apply_apply]
    rfl
  simp only [↓reduceIte,if_neg (show ¬Fintype.card I + (d.bij i).val < Fintype.card I by omega),
    Nat.add_sub_cancel_left,cell_of,Equiv.symm_apply_apply]
  rfl

end
end Twin.Poly
