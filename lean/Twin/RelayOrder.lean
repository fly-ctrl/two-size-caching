import Twin.RelayPermute

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J}
    {p : I ≃ J} {s : Spec} {C Z : ℕ} {f : J → ℝ}
open Line

theorem numbered_len (d : Number I) (L : Line I) (C Z : ℕ) :
    Fintype.card I = (Poly.sheet d L C Z).n := by simp [Poly.sheet,File.n,catalog]

def order (d : Number I) (L : Line I) (C Z : ℕ) :=
  d.bij.trans (finCongr (numbered_len d L C Z))

theorem listed (d : Number I) (L : Line I) (C Z : ℕ) :
    Match L (Poly.sheet d L C Z).line (order d L C Z) := by
  let p := order d L C Z
  have h := numbered_len d L C Z
  constructor
  · intro i
    change (Poly.sheet d L C Z).W.sizes.get (p i)=_
    refine (cell_get _ (p i)).symm.trans ?_
    change cell (List.ofFn (fun j => L.size (d.bij.symm j))) (d.bij i).val=_
    rw [cell_of,Equiv.symm_apply_apply]
  intro i b
  change cell ((List.ofFn fun j => L.l (d.bij.symm j)) ++
      (List.ofFn fun j => L.r (d.bij.symm j)))
    (if b then (Poly.sheet d L C Z).n+(d.bij i).val else (d.bij i).val)=_
  rw [cell_app,← h,List.length_ofFn]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,(d.bij i).isLt,cell_of,Equiv.symm_apply_apply]
    rfl
  simp only [↓reduceIte,if_neg (show ¬Fintype.card I + (d.bij i).val < Fintype.card I by omega),
    Nat.add_sub_cancel_left,cell_of,Equiv.symm_apply_apply]
  rfl

theorem letters (a : Match L U p) (w : L.Word s) :
    w.input.Same (a.word w).input p := by
  refine ⟨by change length I=length J;rw [length,length,Fintype.card_congr p],a.size,?_⟩
  intro i j e
  change (a.word w).req j=p (w.req i)
  rw [(a.word w).twice,unL,unR,a.slot,a.slot,← e]
  exact (w.twice i _).mp rfl

theorem same_budget (a : Match L U p) (s : Spec) (Z : ℕ) :
    U.budget s Z=L.budget s Z := by
  unfold Line.budget allFees
  rw [← p.sum_comp]
  simp only [a.size]

end
end Twin.Relay

