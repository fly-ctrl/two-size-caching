import Twin.PolyCAccept

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
abbrev Arrow (Q A : Type) := Q × A × ℕ
structure Device (Q A : Type) where
  enc : A ↪ ℕ
  start : Q
  final : Q
  edges : Q → A → Finset (Arrow Q A)

noncomputable section
namespace Device
variable {Q A : Type} [Fintype Q] [Fintype A]
def number (q : Q) := (Fintype.equivFin Q q).val

theorem number_inj : Function.Injective (number (Q:=Q)) :=
  fun _ _ e => (Fintype.equivFin Q).injective (Fin.ext e)

variable (B : Device Q A)

def rule (q : Q) (a : A) (r : Arrow Q A) : Rule :=
  ⟨number q,B.enc a,number r.1,B.enc r.2.1,r.2.2⟩

def machine : Machine where
  start := number B.start
  final := {number B.final}
  table := univ.biUnion (fun q => univ.biUnion
    (fun a => (B.edges q a).image (B.rule q a)))

theorem rule_mem (q : Q) (a : A) {r : Arrow Q A} (g : r∈B.edges q a) :
    B.rule q a r ∈ B.machine.table :=
  mem_biUnion.mpr ⟨q,mem_univ _,mem_biUnion.mpr
    ⟨a,mem_univ _,mem_image.mpr ⟨r,g,rfl⟩⟩⟩

theorem unpack {r : Rule} (g : r∈B.machine.table) :
    ∃ q a t, t∈B.edges q a ∧ r=B.rule q a t := by
  obtain ⟨q,_,h⟩ := mem_biUnion.mp g
  obtain ⟨a,_,v⟩ := mem_biUnion.mp h
  obtain ⟨t,e,f⟩ := mem_image.mp v
  exact ⟨q,a,t,e,f.symm⟩

def frame (q : Q) (l : ℕ → A) (h : ℕ) : Config := ⟨number q,h,B.enc ∘ l⟩
def use (l : ℕ → A) (h : ℕ) (r : Arrow Q A) : Config :=
  B.frame r.1 (Function.update l h r.2.1) (move h r.2.2)

theorem accept (q : Q) (l : ℕ → A) (h : ℕ) :
    (B.frame q l h).state∈B.machine.final ↔ q=B.final :=
  mem_singleton.trans number_inj.eq_iff

theorem real_iff (q : Q) (l : ℕ → A) (h : ℕ) (c : Config) :
    real B.machine (B.frame q l h) c ↔ ∃ r∈B.edges q (l h), c=B.use l h r := by
  constructor
  · rintro ⟨b,d,g,y,k⟩
    obtain ⟨q',a,r,f,e⟩ := B.unpack g
    obtain ⟨u,w,s,z,o⟩ := Rule.mk.inj e
    have eq : q=q' := number_inj u
    have ae : l h=a := B.enc.injective w
    subst q' a
    refine ⟨r,f,config_eq s (y.trans (congrArg (move h) o)) ?_⟩
    intro i
    change c.memory i=B.enc (Function.update l h r.2.1 i)
    rw [k]
    change (if i=h then b else (B.frame q l h).memory i)=_
    by_cases g : i=h
    · subst i
      rw [if_pos rfl,Function.update_self]
      exact z
    rw [if_neg g,Function.update_of_ne g]
    rfl
  rintro ⟨r,y,rfl⟩
  refine ⟨B.enc r.2.1,r.2.2,B.rule_mem _ _ y,rfl,?_⟩
  intro i
  change B.enc (Function.update l h r.2.1 i)=if i=h then _ else B.enc (l i)
  by_cases g : i=h
  · subst i
    rw [if_pos rfl,Function.update_self]
  rw [if_neg g,Function.update_of_ne g]

end Device
end

end Counter

end
end Twin.Poly
