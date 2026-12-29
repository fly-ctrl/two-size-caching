import Twin.PolyCDevice

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
def Deterministic (M : Machine) :=
  ∀ r∈M.table, ∀ s∈M.table, r.source=s.source → r.read=s.read → r=s

noncomputable section
namespace Device
variable {Q A : Type} [Fintype Q] [Fintype A]
variable (B : Device Q A)

theorem unique (h : ∀ q a, ∀ u∈B.edges q a, ∀ v∈B.edges q a, u=v) :
    Deterministic B.machine := by
  intro r g s f e b
  obtain ⟨q,a,t,p,rfl⟩ := B.unpack g
  obtain ⟨q',a',v,w,rfl⟩ := B.unpack f
  have c : q=q' := number_inj e
  have d : a=a' := B.enc.injective b
  subst q' a'
  rw [h _ _ _ p _ w]

theorem single {q : Q} (l : ℕ → A) (h : ℕ) {r : Arrow Q A}
    (e : q≠B.final) (f : B.edges q (l h)={r}) :
    Force B.machine (B.frame q l h) (B.use l h r) 1 := by
  refine Force.one (fun a => e ((B.accept _ _ _).mp a))
    ((B.real_iff _ _ _ _).mpr ⟨r,by rw [f]; simp,rfl⟩) ?_
  intro v g
  obtain ⟨s,m,d⟩ := (B.real_iff _ _ _ _).mp g
  rw [f,mem_singleton] at m
  exact d.trans (congrArg _ m)

theorem single_to {q u : Q} (l : ℕ → A) (h d : ℕ) {l' : ℕ → A} {i : ℕ} {a : A}
    (e : q≠B.final) (f : B.edges q (l h)={(u,a,d)})
    (g : Function.update l h a=l') (y : move h d=i) :
    Force B.machine (B.frame q l h) (B.frame u l' i) 1 := by
  have p := B.single l h e f
  rw [← g,← y]
  exact p

theorem stopped {q : Q} (l : ℕ → A) (h : ℕ) (e : B.edges q (l h)=∅)
    {c : Config} {n : ℕ} (p : Walk B.machine (B.frame q l h) c n) :
    c=B.frame q l h := by
  apply noExit _ p
  intro u g
  obtain ⟨_,m,_⟩ := (B.real_iff _ _ _ _).mp g
  rw [e] at m
  exact notMem_empty _ m

end Device
end

end Counter

end
end Twin.Poly

