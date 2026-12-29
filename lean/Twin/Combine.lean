import Twin.Splice
import Twin.Claims

namespace Twin.Net
noncomputable section
variable {N M : Net} {T U w C : ℕ} {s : Spec}
variable (a : N.Ordered s 2 T) (b : M.Ordered s w U) (hw : 2 ≤ w)
include a b hw

theorem splice_fit (p : (N.splice M T).Pick) :
    ((N.splice M T).splitLine w).Fits p C ↔
      (N.splitLine 2).Fits (p ∘ Sum.inl) C ∧
      (M.splitLine w).Fits (p ∘ Sum.inr) C ∧
      ∀ r < 2, N.load (p ∘ Sum.inl) T r + M.load (p ∘ Sum.inr) 0 r ≤ C := by
  let L := (N.splice M T).splitLine w
  have x : L.units p ∘ Sum.inl = (N.splitLine 2).units (p ∘ Sum.inl) := rfl
  have y : L.units p ∘ Sum.inr = (M.splitLine w).units (p ∘ Sum.inr) := rfl
  erw [← Line.binary,splice_lp a b hw,x,y,Line.binary,Line.binary]
  simp only [amount_units, ← Nat.cast_add,Nat.cast_le]

theorem splice_opt {R : N.Pick} {x : M.Id → ℝ} {z : ℕ}
    (good : (N.splitLine 2).Fits R C)
    (top : ∀ y, (N.splitLine 2).LP C y → (N.splitLine 2).profit s y ≤ N.gain s R)
    (middle : ∀ r < 2, (N.load R T r:ℝ) + M.amount x 0 r ≤ C)
    (opt : (M.splitLine w).opt s ((M.splitLine w).LP C) z x) :
    let L := (N.splice M T).splitLine w
    L.opt s (L.LP C) (N.gain s R+z) (Sum.elim ((N.splitLine 2).units R) x) := by
  let u : (N.splice M T).Id → ℝ := Sum.elim ((N.splitLine 2).units R) x
  have p : u ∘ Sum.inl = (N.splitLine 2).units R := rfl
  have q : u ∘ Sum.inr = x := rfl
  change Line.opt _ _ _ _ u
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · erw [splice_lp a b hw,p,q,Line.binary]
    exact ⟨good,opt.1.1,fun r l => by rw [amount_units]; exact middle r l⟩
  · intro y v yy vv e
    obtain ⟨r,t,_⟩ := (splice_lp a b hw y).mp yy
    obtain ⟨l,h,_⟩ := (splice_lp a b hw v).mp vv
    have eq : y ∘ Sum.inr = x := opt.1.2 _ _ t h (fun i => e (.inr i))
    funext i
    rcases i with i|j
    · have hy : 0 ≤ y (.inl i) ∧ y (.inl i) ≤ ((N.job i).d:ℝ) := r.1 i
      have hv : 0 ≤ v (.inl i) ∧ v (.inl i) ≤ ((N.job i).d:ℝ) := l.1 i
      have X : u (.inl i) = if R i then ((N.job i).d:ℝ) else 0 := rfl
      have g := e (.inl i)
      rw [X] at g ⊢
      split_ifs at g ⊢ <;> linarith
    · exact congrFun eq j
  · erw [splice_profit,p,q,a.word.binary_profit,opt.2.1,Nat.cast_add]
    rfl
  · intro y g
    obtain ⟨l,h,_⟩ := (splice_lp a b hw y).mp g
    rw [splice_profit,Nat.cast_add]
    exact add_le_add (top _ l) (opt.2.2 _ h)
end
end Twin.Net
