import Twin.PolyCWindow

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def clip (g : ℕ → Bool) (k i : ℕ) := if i<k then g i else false

theorem clipped_zero (g : ℕ → Bool) : clip g 0=(fun _ => false) := by funext i; simp [clip]
theorem clipped_next (g : ℕ → Bool) (k : ℕ) :
    Function.update (clip g k) k (g k)=clip g (k+1) := by
  funext i
  by_cases h : i=k
  · subst i; simp [clip]
  rw [Function.update_of_ne h]
  unfold clip
  split_ifs <;> first | rfl | omega

theorem osmall (x : Input) : (oracle x).small (x.data.length+1) := by
  intro i
  refine ⟨?_,Nat.zero_le _⟩
  change field x i≤_
  unfold field
  split_ifs
  · omega
  all_goals exact le_trans (Bool.toNat_le _) (Nat.le_add_left _ _)

def reach (t : Term) := (Bound.scale+Bound.fixed 1).plug t.estimate + Bound.fixed 1

theorem clip_val (t : Term) (x : Data) (g : ℕ → Bool) :
    t.val (oracle ⟨x,g⟩)=t.val (oracle ⟨x,clip g ((reach t).eval x.length)⟩) := by
  let k := t.estimate.eval (x.length+1)
  refine window (k:=k) t rfl ?_ (t.cost_le _ _ (osmall _))
  intro i e
  have h : (reach t).eval x.length=k+1 := by
    rw [reach,Bound.add_eq,Bound.compose]; rfl
  have u : (i-1)/2<k+1 := by omega
  simp only [oracle,field,clip,h,u,↓reduceIte]

theorem witness {A : Language} (a : LocalNP A) :
    ∃ (t : Term) (c : Cmd) (p : Bound),
      (∀ x : Input, Exec x c init (init.set 0 (t.val (oracle x))) (p.eval x.data.length)) ∧
      (∀ x, A x ↔ ∃ g, t.val (oracle ⟨x,g⟩)=0) ∧
      ∀ x, A x → ∃ g, t.val (oracle ⟨x,clip g ((reach t).eval x.length)⟩)=0 := by
  obtain ⟨t,b⟩ := local_form a
  obtain ⟨c,p,d⟩ := decideRun t
  refine ⟨t,c,p,d,b,?_⟩
  intro x h
  obtain ⟨g,e⟩ := (b x).mp h
  exact ⟨g,(clip_val t x g).symm.trans e⟩

end Counter

end
end Twin.Poly
