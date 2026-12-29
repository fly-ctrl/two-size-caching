import Twin.SeamSound

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}

def init (x : Bits v) : Bits v := fun i => if i.val=0 then x i else true

def table (s : Spec) (x : Bits v) := grid s (init x) 0

theorem first_limit (s : Spec) (x : Bits v) (a : begins F) :
    pre (table s x) 1 ≤ 2*s.L ∧ (off x → pre (table s x) 1=s.L) := by
  obtain ⟨e,_,_,d⟩ := a
  have g := left_col (table s x) (e 0)
  rw [d] at g
  change pre (table s x) 1=pre _ 0 + _ at g
  rw [pre_zero,zero_add] at g
  rw [g,table,grid,weight_side,init,if_pos d]
  constructor
  · split <;> omega
  intro u
  rw [if_pos (u _ d),one_mul]

theorem upper (s : Spec) (x : Bits v) (i) : table s x i ≤ raised v i*s.L := by
  unfold table grid
  apply Nat.mul_le_mul_right
  by_cases a : i.val=1
  · rw [raised,if_pos a]
    unfold weight
    split_ifs <;> omega
  apply le_trans _ (inclusive i)
  simp only [first,weight,init]
  split
  next k =>
    by_cases b : i.val/2=0
    · have c : i.val=0 := by omega
      simp only [if_pos b,if_pos (show true=decide (i.val%2=0) by simp [c])]
      split <;> omega
    simp only [if_neg b,le_refl]
  exact le_rfl

theorem arrange {x : Bits v} (s : Spec) (h : F.sat x) :
    (body s F).Plan (capacity s v) (table s x) (stop s v) 0 := by
  have a : (openSlab s v).Plan (capacity s v) (table s x) (table s x) 0 :=
    Plain.plan (upper s x) (grid_ok _ _ _) (.refl _) false
  have p : ∀ i,x i=true → init x i=true := by intro i e;simp [init,e]
  have w := line_plan (line_plan (tail_plan s x) true F.pos) false F.neg
  rw [clean h.1,clean h.2] at w
  exact a.seq (w (init x) p 0)

theorem housed {x : Bits v} (s : Spec) (h : F.sat x) :
    ∃ (p : chosen s F), ∃ d,
    Housed ((body s F).out 0) (capacity s v) 0 (body s F).duration
      (table s x) (stop s v) p d ∧
    (body s F).path.value s p=target s F := by
  obtain ⟨p,d,a,b⟩ := arrange s h 0
  rw [zero_add] at a
  rw [zero_mul,add_zero,term] at b
  exact ⟨p,d,a,Nat.eq_of_mul_eq_mul_right s.scale_pos b⟩

end
end Twin.Seam
