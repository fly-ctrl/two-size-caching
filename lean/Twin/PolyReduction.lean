import Twin.PolyBoth

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Reduction

inductive Want where
  | path
  | cache (b : Bool)

def Want.language (s : Spec) : Want → Language
  | .path => flow s
  | .cache b => caching s b

def translate (s : Spec) {n : ℕ} (G : Graph n) (k : ℕ) : Want → File
  | .path => sheet (net s G k).num (path s G k) (cap s k) (target s G k)
  | .cache false => ⟨bypassWire s G k,cap s k,optionalBudget s G k⟩
  | .cache true => ⟨mandatoryWire s G k,cap s k+s.b,forcedBudget s G k⟩

variable (s : Spec)

theorem translate_iff {n : ℕ} (G : Graph n) (k : ℕ) (hn : 0<n) (hk : 0<k) (w : Want) :
    G.Independent k ↔ w.language s (translate s G k w).code := by
  have g := path_present s G k hn
  have v := cap_good s k hk
  obtain ⟨a,b,c,d⟩ := graphs_on_lists s G k hn
  cases w with
  | path =>
    exact (graph_path s G k).trans (flow_iff s _ (word s G k) g v).symm
  | cache m =>
    simp only [Want.language,caching,language_code,File.Cache]
    cases m
    · rw [c,translate]
      have h : (File.mk (bypassWire s G k) (cap s k) (optionalBudget s G k)).full s := by
        rw [bypass_eq]
        exact encoded_full _ _ (word _ _ _) g v
      exact ⟨fun e => ⟨h,a,e⟩,fun e => e.2.2⟩
    · rw [d,translate]
      have h : (File.mk (mandatoryWire s G k) (cap s k+s.b) (forcedBudget s G k)).full s := by
        rw [mandatory_eq]
        exact encoded_full _ _ (word _ _ _).expanded (padded g) (Nat.le_add_left _ _)
      exact ⟨fun e => ⟨h,b,e⟩,fun e => e.2.2⟩

variable {n k : D → ℕ} {G : ∀ x, Graph (n x)}

theorem Matrix.column (a : Matrix R G) (b : Easy R k) (l : Bool) :
    Flat R (fun x => List.ofFn (fun i =>
      (path s (G x) (k x)).atTime (((Reduction.net s (G x) (k x)).num.bij.symm i),l))) := by
  have h := a.net s b
  simp only [path,moment_eq]
  exact h.column (h.moment a.size.succ l)

theorem Matrix.translate (a : Matrix R G) (b : Easy R k) (w : Want) :
    Reader R (fun x => Poly.translate s (G x) (k x) w) := by
  cases w with
  | path =>
    exact ⟨⟨(a.net s b).column (demand R),(a.column s b false).app (a.column s b true)⟩,
      b.capacity s,a.target s b⟩
  | cache m =>
    cases m
    · exact ⟨a.optional s b,b.capacity s,a.budget s b⟩
    · exact ⟨a.forced s b,(b.capacity s).add (num _ s.b),a.guardBudget s b⟩

theorem from_graph {A : Language} {n k : Data → ℕ} {G : ∀ x, Graph (n x)}
    (a : Matrix tape G) (b : Easy tape k) (hn : ∀ x, 0<n x) (hk : ∀ x, 0<k x)
    (p : ∀ x, A x ↔ (G x).Independent (k x)) (w : Want) : ManyOne A (w.language s) :=
  reduce (a.translate s b w).code fun x => (p x).trans (translate_iff s _ _ (hn x) (hk x) w)

end
end Twin.Poly

