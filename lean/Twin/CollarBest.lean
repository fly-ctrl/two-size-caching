import Twin.CollarLast

namespace Twin.Collar
open Finset Direct

namespace Small
open Poly
variable {I : Type} [Fintype I] {s : Spec} {C Z : ℕ} {W : Input I} [DecidableEq I]
   (a : C<2*s.a) (sizes : ∀ i,s.size (W.size i))

include a sizes
theorem optimal {x : Inventory I} (r : W.Run true C x) :
    W.cost s (last W) ≤ W.cost s x := by
  unfold Input.cost
  apply sum_le_sum
  intro t _
  by_cases h : x t.val (W.req t)=true
  · have q : last W t.val (W.req t)=true := by
      rcases t with ⟨_|u,v⟩
      · simp only [r.empty,Bool.false_eq_true] at h
      exact (after W ⟨u,by omega⟩ _).mpr (one a sizes r _ _ h)
    rw [if_pos q]
    exact Nat.zero_le _
  rw [if_neg h]
  split <;> omega

theorem decide_cost (g : s.b≤C) : W.Static s true C Z ↔ W.cost s (last W)≤Z := by
  constructor
  · rintro ⟨x,d,u,_,h⟩
    exact (optimal a sizes u).trans h
  exact fun e => ⟨_,_,run W g sizes,placed W g sizes,e⟩

omit a sizes
def step (s : Spec) (F : File) (u : ℕ) :=
  if 0<u ∧ F.sym (u-1)=F.sym u then 0 else s.fee (F.size (F.sym u))

def payment (s : Spec) (F : File) := ∑ t : Fin F.m, step s F t.val

theorem charge (s : Spec) (F : File) (h : F.W.Ok) :
    payment s F=(F.W.input h).cost s (last (F.W.input h)) := by
  unfold payment Input.cost
  apply sum_congr rfl
  intro t _
  have g : (0<t.val ∧ F.sym (t.val-1)=F.sym t.val) ↔
      last (F.W.input h) t.val ((F.W.input h).req t)=true := by
    rcases t with ⟨_|u,v⟩
    · simp [last]
    change (0<u+1 ∧ F.sym ((u+1)-1)=F.sym (u+1)) ↔ _
    let j : Fin F.m := ⟨u,by omega⟩
    rw [Nat.add_sub_cancel,and_iff_right (by omega),sym_get F h j,
      sym_get F h ⟨u+1,v⟩,← Fin.ext_iff]
    exact eq_comm.trans (after (F.W.input h) j _).symm
  exact if_congr g rfl (congrArg s.fee
    ((congrArg F.size (sym_get F h t)).trans (size_get F ((F.W.input h).req t))))
end Small

end Twin.Collar
