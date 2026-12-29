import Twin.PolyCBoot

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

noncomputable section
open TM

theorem guess_mark (c : Cmd) (x : Data) (g : ℕ → Bool) (k : ℕ) (b : Bool) :
    Function.update (reel c ⟨x,g⟩ init) k ((reel c ⟨x,g⟩ init k).guess b) =
    reel c ⟨x,Function.update g k b⟩ init := by
  funext i
  by_cases h : i=k
  · subst i
    simp only [reel,cells,Letter.guess,Function.update_self]
  rw [Function.update_of_ne h]
  simp only [reel,cells,Function.update_of_ne h]

def front (c : Cmd) (x : Data) (g : ℕ → Bool) (k : ℕ) :=
  pose true (Mode.guess (Q:=PC c)) ⟨x,g⟩ init k
def firstPC (c : Cmd) (x : Input) := pose true (.scan (entry c)) x init 0

variable (c : Cmd) (x : Data) (g : ℕ → Bool) (k : ℕ)

theorem guess_steps (e : Config) : real (machine c true) (front c x g k) e ↔
    e=pose true (.back (entry c)) ⟨x,g⟩ init k ∨
    ∃ b, e=front c x (Function.update g k b) (k+1) := by
  rw [machine,front,pose,Device.real_iff]
  simp only [engine,edges,↓reduceIte,mem_insert,mem_singleton]
  constructor
  · rintro ⟨r,(rfl|rfl|rfl),rfl⟩
    · right
      refine ⟨true,?_⟩
      simp only [Device.use,guess_mark]
      rfl
    · right
      refine ⟨false,?_⟩
      simp only [Device.use,guess_mark]
      rfl
    left
    simp only [Device.use,no_write]
    rfl
  rintro (rfl|⟨b,rfl⟩)
  · exact ⟨_,.inr (.inr rfl),by simp only [Device.use,no_write]; rfl⟩
  cases b
  · exact ⟨_,.inr (.inl rfl),by simp only [Device.use,guess_mark]; rfl⟩
  exact ⟨_,.inl rfl,by simp only [Device.use,guess_mark]; rfl⟩

theorem guess_path :
    Reach (machine c true) ((machine c true).first x) (front c x (clip g k) k) (k+1) := by
  induction k with
  | zero =>
    rw [clipped_zero]
    exact (booting c true x).1
  | succ k ih =>
    apply ih.seq
    apply Reach.one
    apply (guess_steps _ _ _ _ _).mpr
    exact .inr ⟨g k,by rw [clipped_next]⟩

theorem guess_reach :
    Reach (machine c true) ((machine c true).first x) (firstPC c ⟨x,clip g k⟩)
      (k*2+3) := by
  have y := Reach.one ((guess_steps c x (clip g k) k _).mpr (.inl rfl))
  exact (((guess_path c x g k).seq y).seq (back _ _ _ _ _).1).mono (by omega)
end

end Counter

end
end Twin.Poly
