import Twin.Pad

/-! Static, contiguous addresses. Every job begins at a multiple of its size. -/
namespace Twin

def Apart (u d v e : ℕ) := u+d ≤ v ∨ v+e ≤ u

theorem Apart.symm {u d v e : ℕ} (h : Apart u d v e) : Apart v e u d := Or.symm h

def Line.Fixed {I : Type} (L : Line I) (p : I → Bool) (C : ℕ) (addr : I → ℕ) : Prop :=
  (∀ i, p i = true → L.size i ∣ addr i ∧ addr i + L.size i ≤ C) ∧
  ∀ i j, i ≠ j → p i = true → p j = true → L.l i < L.r j → L.l j < L.r i →
    Apart (addr i) (L.size i) (addr j) (L.size j)

namespace Job

def before (i j : Job) := i.r < j.l ∨ (i.r = j.l ∧ i.j ≤ j.i)

theorem before.disjoint {i j : Job} (h : i.before j)
    (x : j.l < i.r ∨ (j.l = i.r ∧ j.i < i.j)) : False := by
  unfold before at h
  omega

end Job
/-!
An actual history has a single address per identity. At service, all
post-service residents and a compulsory current page must fit side by side.
-/
namespace Input
variable {I : Type} (W : Input I)

def needs (f : Bool) (x : Inventory I) (t : Fin W.len) (i : I) :=
  (f = true ∧ i = W.req t) ∨ x (t.val+1) i = true

def Places (f : Bool) (x : Inventory I) (C : ℕ) (d : I → ℕ) :=
  (∀ t i, W.needs f x t i → W.size i ∣ d i ∧ d i + W.size i ≤ C) ∧
  ∀ t i j, i ≠ j → W.needs f x t i → W.needs f x t j →
    Apart (d i) (W.size i) (d j) (W.size j)

variable [Fintype I]

def Static (s : Spec) (f : Bool) (C B : ℕ) :=
  ∃ x d, W.Run f C x ∧ W.Places f x C d ∧ W.cost s x ≤ B

theorem weak {s : Spec} {f : Bool} {C B : ℕ} (h : W.Static s f C B) : W.CacheYes s f C B := by
  obtain ⟨x,_,a,_,b⟩ := h
  exact ⟨x,a,b⟩

end Input

namespace Line
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {p : I → Bool}
variable {f : Bool} {C : ℕ} {d : I → ℕ} (a : L.Word s)

def covers (L : Line I) (i : I) (t : ℕ) := L.l i ≤ t ∧ t ≤ L.r i

theorem Word.served {t : Fin a.input.len} {i : I}
    (h : a.input.needs f (L.retain p) t i) :
    L.covers i t.val ∧ (p i = true ∨ (f = true ∧ (t.val = L.l i ∨ t.val = L.r i))) := by
  have u := a.order i
  rcases h with ⟨b,e⟩|g
  · have q := (a.twice t i).mp e.symm
    exact ⟨by unfold Line.covers; omega,Or.inr ⟨b,q⟩⟩
  unfold retain at g
  split at g
  · exact ⟨by unfold Line.covers; omega,Or.inl g⟩
  contradiction

include a in
theorem shared {i j : I} {t : ℕ} (x : L.covers i t) (y : L.covers j t) :
    L.l i < L.r j := by
  unfold Line.covers at x y
  have g : L.l i ≠ L.r j := fun h => Bool.false_ne_true
    (congrArg Prod.snd (a.unique (show L.atTime (i,false) = L.atTime (j,true) from h)))
  omega

end Line
end Twin

