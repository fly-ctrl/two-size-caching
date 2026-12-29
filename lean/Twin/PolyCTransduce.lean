import Twin.PolyCSweep

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM

/-- A deterministic single tape writes the answer in the original input
    alphabet. Its head is reset and every unused cell is blank. -/
def Computes (f : Data → Data) :=
  ∃ (M : Machine) (d : ℕ), Deterministic M ∧ ∀ x, ∃ e : Config,
    Reach M (M.first x) e ((x.length+2)^d) ∧ e.state∈M.final ∧
    (∀ u, ¬real M e u) ∧ e.head=0 ∧ e.memory=initial (f x)

def Karp (A B : Language) := ∃ f, Computes f ∧ ∀ x, A x ↔ B (f x)
def NPComplete (B : Language) := NP B ∧ ∀ A, NP A → Karp A B

theorem sweeps {x y : Data} {c : Cmd} {n : ℕ}
    (g : Exec (emptyGuess x) c init (result y) n) :
    Force (machine c false) ((machine c false).first x) (printed c y)
      (1+n*(n*2+4)+1+(boundary x y*2+2)) :=
  (((booting c false x).seq (verified false _ g)).seq (last _ _ _ _)).seq (clean _ _ _)

theorem bits_out (P : Program) (x : Data) :
    (P.emit x).length ≤ (reach P.size).eval x.length := by
  simp only [Program.emit,List.length_ofFn]
  have e := (P.size.le_cost (tape x)).trans (P.size.cost_le _ _ (small x))
  rw [reach,Bound.add_eq,Bound.compose]
  exact e.trans (Nat.le_succ _)

theorem printer_time (P : Program) : Computes P.emit := by
  obtain ⟨c,p,h⟩ := writeRun P
  let q := Bound.fixed 1+cost p+(Bound.scale+reach P.size)*Bound.fixed 2+Bound.fixed 2
  obtain ⟨d,b⟩ := q.power
  refine ⟨machine c false,d,deterministic c,fun x => ⟨printed c (P.emit x),?_,?_,?_,rfl,?_⟩⟩
  · apply (sweeps (h (emptyGuess x))).1.mono
    apply le_trans _ (b x.length)
    change 1+p.eval x.length*(p.eval x.length*2+4)+1+(boundary x (P.emit x)*2+2) ≤
      1+(cost p).eval x.length+(x.length+(reach P.size).eval x.length)*2+2
    rw [cost_eq,boundary]
    have := bits_out P x
    omega
  · exact ((engine c false).accept _ _ _).mpr rfl
  · intro v a
    rw [machine,printed,Device.real_iff] at a
    obtain ⟨_,e,_⟩ := a
    exact notMem_empty _ e
  funext i
  exact original _ _

theorem karp {A B : Language} (p : ManyOne A B) : Karp A B := by
  obtain ⟨P,d,f⟩ := p
  exact ⟨P.emit,printer_time P,fun x => (f x).2.2⟩

theorem np_complete (s : Spec) (w : Want) : NPComplete (w.language s) :=
  ⟨target s w,fun _ a => karp (TM.hardness s w a)⟩

theorem np_complete12 (u v : ℕ) (hu : 0<u) (hv : 0<v) (w : Want) :
    NPComplete (w.language (Reduction.oneTwo u v hu hv)) :=
  np_complete _ _

end Counter

end
end Twin.Poly

