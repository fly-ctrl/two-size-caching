import Twin.PolyCPlan

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM

def real (M : Machine) (c e : Config) := ∃ b d,
    Rule.mk c.state (c.memory c.head) e.state b d ∈ M.table ∧
    e.head=move c.head d ∧ ∀ i, e.memory i=(if i=c.head then b else c.memory i)

def after (c : Config) (q b d : ℕ) : Config :=
  ⟨q,move c.head d,fun i => if i=c.head then b else c.memory i⟩

theorem config_eq {c e : Config} (s : c.state=e.state) (h : c.head=e.head)
    (v : ∀ i, c.memory i=e.memory i) : c=e := by
  cases c
  cases e
  congr
  exact funext v

theorem sameStep {M : Machine} {c e : Config} (a : M.step c e) :
    e=c ∨ real M c e := by
  obtain ⟨b,d,(⟨g,t,rfl⟩ | y),u,k⟩ := a
  · left
    apply config_eq g.symm u
    intro i
    rw [k]
    split
    · next r => rw [r,t]
    rfl
  exact Or.inr ⟨b,d,y,u,k⟩

inductive Chain (r : Config → Config → Prop) : Config → Config → ℕ → Prop
  | nil (c : Config) : Chain r c c 0
  | cons {c e u : Config} {n : ℕ} : r c e → Chain r e u n → Chain r c u (n+1)

abbrev Walk (M : Machine) := Chain (real M)

def Reach (M : Machine) (c d : Config) (n : ℕ) := ∃ k, k≤n ∧ Walk M c d k
def Force (M : Machine) (c d : Config) (n : ℕ) :=
  Reach M c d n ∧ ∀ (e : Config) (j : ℕ), e.state∈M.final → Walk M c e j →
    ∃ l, Walk M d e l

variable {M : Machine} {c d e : Config} {n m : ℕ}
theorem Walk.join (a : Walk M c d n) (b : Walk M d e m) : Walk M c e (n+m) := by
  induction a with
  | nil => simpa using b
  | cons p _ ih => rw [Nat.succ_add]; exact Chain.cons p (ih b)

theorem Reach.refl (M : Machine) (c : Config) : Reach M c c 0 := ⟨0,le_rfl,.nil _⟩
theorem Reach.seq (a : Reach M c d n) (b : Reach M d e m) : Reach M c e (n+m) := by
  obtain ⟨i,u,g⟩ := a
  obtain ⟨j,v,h⟩ := b
  exact ⟨_,Nat.add_le_add u v,g.join h⟩
theorem Reach.mono (a : Reach M c d n) (p : n≤m) : Reach M c d m :=
  let ⟨k,u,g⟩ := a
  ⟨k,u.trans p,g⟩
theorem Reach.one (a : real M c d) : Reach M c d 1 := ⟨1,le_rfl,.cons a (.nil _)⟩

theorem Force.refl (M : Machine) (c : Config) : Force M c c 0 :=
  ⟨Reach.refl _ _,fun _ n _ a => ⟨n,a⟩⟩
theorem Force.seq (a : Force M c d n) (b : Force M d e m) : Force M c e (n+m) := by
  refine ⟨a.1.seq b.1,?_⟩
  intro u k g y
  obtain ⟨l,v⟩ := a.2 u k g y
  exact b.2 u l g v
theorem Force.mono (a : Force M c d n) (p : n≤m) : Force M c d m :=
  ⟨a.1.mono p,a.2⟩
theorem Force.one (a : c.state∉M.final) (h : real M c d) (u : ∀ e, real M c e → e=d) :
    Force M c d 1 := by
  refine ⟨Reach.one h,?_⟩
  intro e l b g
  cases g with
  | nil => exact (a b).elim
  | cons p f => exact ⟨_,(u _ p) ▸ f⟩

end Counter

end
end Twin.Poly
