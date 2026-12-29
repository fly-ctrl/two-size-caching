import Twin.PolyCWalk

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
variable {M : Machine} {x : Data} {T : ℕ} {c d : Config} {n : ℕ}

theorem real.permit (a : real M c d) : M.step c d := by
  obtain ⟨b,t,h,g,y⟩ := a
  exact ⟨b,t,.inr h,g,y⟩

theorem Walk.to_steps (a : Walk M c d n) :
    ∃ h : ℕ → Config, h 0=c ∧ (∀ i, i<n → M.step (h i) (h (i+1))) ∧ h n=d := by
  induction a with
  | nil c => exact ⟨fun _ => c,rfl,fun _ b => by omega,rfl⟩
  | @cons v u w l y _ ih =>
    obtain ⟨h,g,k,b⟩ := ih
    refine ⟨fun i => Nat.casesOn i v h,rfl,?_,b⟩
    intro i e
    cases i with
    | zero =>
      change M.step v (h 0)
      rw [g]
      exact y.permit
    | succ i => exact k i (Nat.lt_of_succ_lt_succ e)

theorem reached (h : ℕ → Config) (b : ∀ i, i<T → M.step (h i) (h (i+1))) :
    Reach M (h 0) (h T) T := by
  induction T with
  | zero => exact Reach.refl _ _
  | succ T ih =>
    have a := ih (fun i e => b i (Nat.lt_succ_of_lt e))
    rcases sameStep (b T (Nat.lt_succ_self _)) with e|e
    · rw [e]
      exact a.mono (Nat.le_succ _)
    exact a.seq (Reach.one e)

theorem accepts_iff : M.accepts x T ↔ ∃ d, Reach M (M.first x) d T ∧ d.state∈M.final := by
  constructor
  · rintro ⟨h,g,s,b⟩
    exact ⟨h T,by rw [← g]; exact reached h s,b⟩
  rintro ⟨d,⟨i,b,y⟩,h⟩
  obtain ⟨v,t,p,u⟩ := y.to_steps
  exact TM.padded _ _ _ _ b ⟨v,t,p,u ▸ h⟩

theorem noExit (a : ∀ v, ¬real M c v) (h : Walk M c d n) : d=c := by
  cases h with
  | nil => rfl
  | cons y _ => exact (a _ y).elim

end Counter

end
end Twin.Poly
