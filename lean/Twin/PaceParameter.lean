import Twin.PaceCost

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

/-- A terminating, deterministic single-tape computation on the
unary parameter alone. No oracle for an arbitrary parameter function. -/
def Supply (p : ℕ → Data) :=
  ∃ M : TM.Machine, Counter.Deterministic M ∧ ∀ k, ∃ (c : TM.Config) (t : ℕ),
    Counter.Walk M (M.first (List.replicate k true)) c t ∧ c.state∈M.final ∧
    (∀ u, ¬Counter.real M c u) ∧ c.head=0 ∧ c.memory=TM.initial (p k)

theorem empty_supply : Supply (fun _ => []) := by
  obtain ⟨M,d,h,a⟩ := Counter.printer_time ⟨.lit 0,.lit 0⟩
  refine ⟨M,h,fun k => ?_⟩
  obtain ⟨c,⟨t,_,v⟩,m,f,u,y⟩ := a (List.replicate k true)
  exact ⟨c,t,v,m,f,u,by simpa [Program.emit,Term.val] using y⟩

def loaded (p : ℕ → Data) (K : Data → ℕ) (x : Data) := p (K x) ++ x
def budget (p : ℕ → Data) (k : ℕ) := 2*(k+(p k).length+1)

def Recognizes (K : Data → ℕ) (B : Language) (p : ℕ → Data) (c : Code) :=
  ∀ x, let m := c.device (loaded p K x)
       0<m.words ∧ m.words≤budget p (K x) ∧ 0<m.turns ∧ (B x ↔ m.yes)

def XNLP (K : Data → ℕ) (B : Language) :=
  ∃ (p : ℕ → Data) (c : Code), Supply p ∧ Recognizes K B p c

def Maps (K : Data → ℕ) (A B : Language) (U : Data → ℕ) (scale extra : ℕ) :=
  ∃ (p : ℕ → Data) (P : Program) (c : Counter.Cmd) (d : ℕ),
    Supply p ∧ ∀ x,
      let z := loaded p K x
      let y := P.emit z
      Prints c d z y ∧ (A x ↔ B y) ∧ U y ≤ budget p (K x)*scale+extra

def Complete (U : Data → ℕ) (B : Language) (scale extra : ℕ) :=
  XNLP U B ∧ ∀ K A, XNLP K A → Maps K A B U scale extra

theorem memory {K : Data → ℕ} {B : Language} (u : XNLP K B) :
    ∃ (p : ℕ → Data) (c : Code) (d : ℕ), Supply p ∧ Recognizes K B p c ∧
      ∀ x, let z := loaded p K x
           c.bounded z d ∧ ∀ r a, (c.device z).Run r a → c.Budgeted z r a d := by
  obtain ⟨p,c,g,h⟩ := u
  obtain ⟨d,k⟩ := c.polynomial
  exact ⟨p,c,d,g,h,fun _ => ⟨k _,fun _ _ a => Code.scope (k _) a⟩⟩

end RAM

end
end Twin.Pace

