import Twin.PaceReadable

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
variable {A : D → Scheme}

theorem Translates.congr {enc : D → Data} {s : Spec} {w : Want}
    {Q P : D → Prop} {f : D → ℕ} (h : Translates enc P s w f)
    (g : ∀ x, Q x ↔ P x) : Translates enc Q s w f := by
  simpa only [show Q=P from funext (fun x => propext (g x))] using h

theorem Readable.compile {enc : D → Data} (u : Readable (byte enc) A)
    (s : Spec) (w : Want) (l : ∀ x, 0<(A x).lanes) (r : ∀ x, 0<(A x).steps) :
    Translates enc (fun x => (A x).yes) s w (fun x => 4*(A x).lanes*s.L+extra s w) :=
  (u.source.reduce s w u.steps l r).congr fun x => Scheme.equivalence (r x)

/-- Binary languages admitting fixed expressions for the layer bounds
and all local predicates. Exactly K label positions per layer. -/
def Layers (K : Data → ℕ) (B : Language) :=
  ∃ B' : Data → Scheme, Readable tape B' ∧
    ∀ x, (B' x).lanes=K x ∧ 0<K x ∧ 0<(B' x).steps ∧ (B x ↔ (B' x).yes)

theorem lower {K : Data → ℕ} {B : Language} (h : Layers K B) (s : Spec) (w : Want) :
    Translates id B s w (fun x => 4*K x*s.L+extra s w) := by
  obtain ⟨A,u,g⟩ := h
  have v : Readable (byte id) A := u
  have y := v.compile s w (fun x => (g x).1.symm ▸ (g x).2.1)
    (fun x => (g x).2.2.1)
  have m : K=(fun x => (A x).lanes) := funext fun _ => (g _).1.symm
  rw [m]
  exact y.congr fun _ => (g _).2.2.2

end
end Twin.Pace

