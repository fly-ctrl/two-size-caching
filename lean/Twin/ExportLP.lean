import Twin.Export
import Twin.Exactness

/-! A list in construction-ID order that represents the certified LP point in occupied units. -/
namespace Twin

variable {I : Type} [Fintype I]

def Number.readUnits (d : Number I) (q : List ℕ) (i : I) : ℝ :=
  ((q[d.code i]?.getD 0 : ℕ) : ℝ)

theorem Number.read_list (d : Number I) (f : I → ℕ) :
    d.readUnits (d.list f) = fun i => (f i : ℝ) := by
  funext i
  rw [Number.readUnits,d.list_eq,List.getElem?_ofFn,dif_pos (d.bound i)]
  change ((f (d.bij.symm (d.bij i)) : ℕ) : ℝ) = _
  rw [Equiv.symm_apply_apply]

namespace Reduction
open Line

variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

def leading : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k*s.m)

theorem leading_eq (h : k*s.m ≤ n) : leading s (n:=n) k = activeSet s k h := by
  ext i
  simp only [leading,Finset.mem_filter,Finset.mem_univ,true_and,activeSet,Finset.mem_image]
  constructor
  · intro g
    exact ⟨⟨i.val,g⟩,rfl⟩
  · rintro ⟨v,rfl⟩
    exact v.isLt

private def coordinate (N : Net) (p : N.Pick) (R : Finset (Fin n)) (a : ℕ) (i : N.Id) :=
  if p i = true ∧ ∃ v ∈ R, (N.job i).i = v.val+1 then a else 0

def amountAt : (net s G k).Id → ℕ :=
  coordinate (net s G k) (Track.mask s 0 (tests s G k)) (leading s (n:=n) k) s.a

def lpList := (net s G k).num.list (amountAt s G k)
def lpListForced := (Wire.more (net s G k).num).list
  (Sum.elim (amountAt s G k) (fun _ => s.b))

theorem lpLists (h : k*s.m ≤ n) :
    let d := (net s G k).num
    d.readUnits (lpList s G k) = offered s G k h ∧
    (Wire.more d).readUnits (lpListForced s G k) = fill s (offered s G k h) := by
  have f : (fun i => (amountAt s G k i:ℝ)) = offered s G k h := by
    funext i
    simp only [amountAt, coordinate, leading_eq s k h, offered, Net.ticket]
    split <;> simp
  dsimp only [lpList,lpListForced]
  rw [Number.read_list,Number.read_list]
  refine ⟨f,?_⟩
  funext j
  cases j with
  | inl i => exact congrFun f i
  | inr t => rfl

theorem lpList_lengths :
    (lpList s G k).length = (net s G k).count ∧
    (lpListForced s G k).length = 3*(net s G k).count := by
  simp only [lpList,lpListForced, Number.list_eq, List.length_ofFn,
    Net.count,true_and]
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold Line.length
  omega

end Reduction
end Twin
