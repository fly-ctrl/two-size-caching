import Twin.Time

/-!
The final path is the ordinal list of endpoints. Position 0 is the first
request. A Boolean tag is false at the first occurrence and true at the second.
-/
namespace Twin

structure Line (I : Type) where
  atTime : I × Bool → ℕ
  size : I → ℕ

namespace Line
variable {I : Type} (L : Line I)

def l (i : I) := L.atTime (i,false)
def r (i : I) := L.atTime (i,true)
def active (t : ℕ) (i : I) := L.l i ≤ t ∧ t < L.r i
instance (t : ℕ) (i : I) : Decidable (L.active t i) := by unfold active; infer_instance

variable [Fintype I]
def length (I : Type) [Fintype I] := Fintype.card I * 2

structure Word (s : Spec) : Prop where
  order : ∀ i, L.l i < L.r i
  bound : ∀ e, L.atTime e < length I
  unique : Function.Injective L.atTime
  sizes : ∀ i, s.size (L.size i)

def value (s : Spec) (p : I → Bool) :=
  ∑ i, if p i then s.fee (L.size i) else 0

def useAt (p : I → Bool) (t : ℕ) :=
  ∑ i, if p i then (if L.active t i then L.size i else 0) else 0

def Fits (p : I → Bool) (C : ℕ) := ∀ t, L.useAt p t ≤ C

def PathYes (s : Spec) (C Z : ℕ) :=
  ∃ p : I → Bool, L.Fits p C ∧ Z ≤ L.value s p

variable {L} {s : Spec}

/-- There are exactly two occupied event slots per identity, with no blank slots. -/
def Word.slot (a : L.Word s) : (I × Bool) ≃ Fin (length I) :=
  let f := fun e => (⟨L.atTime e, a.bound e⟩ : Fin (length I))
  scanEquiv f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => a.unique (congrArg Fin.val h), by rw [Fintype.card_fin]; simp [length]⟩)

theorem Word.covers (a : L.Word s) (t : ℕ) (h : t < length I) :
    ∃! e, L.atTime e = t := by
  obtain ⟨e,g⟩ := a.slot.surjective ⟨t,h⟩
  have eq : L.atTime e = t := congrArg Fin.val g
  exact ⟨e,eq,fun _ h' => a.unique (h'.trans eq.symm)⟩

def Word.req (a : L.Word s) (t : Fin (length I)) : I := (a.slot.symm t).1

@[simp] theorem Word.req_slot (a : L.Word s) (i : I) (b : Bool) :
    a.req (a.slot (i,b)) = i := by simp [req]

theorem Word.twice (a : L.Word s) (t : Fin (length I)) (i : I) :
    a.req t = i ↔ t.val = L.l i ∨ t.val = L.r i := by
  constructor
  · intro eq
    obtain ⟨⟨j,b⟩,rfl⟩ := a.slot.surjective t
    rw [req_slot] at eq
    subst i
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h|h)
    · have : t = a.slot (i,false) := Fin.ext h
      rw [this, req_slot]
    · have : t = a.slot (i,true) := Fin.ext h
      rw [this, req_slot]

end Line

namespace Rank
variable {E : Type} [Fintype E] (f : E → ℕ)

variable (c : Number E)

/-- Endpoints sharing date, column and kind are ordered by construction ID. -/
def key (e : E) := f e * Fintype.card E + c.code e
def pos (e : E) := (Finset.univ.filter (fun j => key f c j < key f c e)).card

theorem lift {i j : E} (h : f i < f j) : key f c i < key f c j :=
  radix h (c.bound i)

theorem key_inj : Function.Injective (key f c) := by
  intro i j h
  have e : f i = f j := by
    rcases lt_trichotomy (f i) (f j) with g|g|g
    · exact (ne_of_lt (lift f c g) h).elim
    · exact g
    · exact (ne_of_lt (lift f c g) h.symm).elim
  unfold key at h
  rw [e] at h
  exact c.unique (Nat.add_left_cancel h)

theorem mono {i j : E} (h : key f c i < key f c j) : pos f c i < pos f c j := by
  apply Finset.card_lt_card
  have sub : Finset.univ.filter (fun k => key f c k < key f c i) ⊆
      Finset.univ.filter (fun k => key f c k < key f c j) := by
    intro k g
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp g).2.trans h)⟩
  exact (Finset.ssubset_iff_of_subset sub).mpr ⟨i,by simp [h],by simp⟩

theorem lt {i j : E} (h : f i < f j) : pos f c i < pos f c j := mono f c (lift f c h)
theorem inj : Function.Injective (pos f c) := by
  intro i j g
  rcases lt_trichotomy (key f c i) (key f c j) with h|h|h
  · exact (ne_of_lt (mono f c h) g).elim
  · exact key_inj f c h
  · exact (ne_of_lt (mono f c h) g.symm).elim

theorem bound (i : E) : pos f c i < Fintype.card E := by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨i, Finset.mem_univ _, by simp⟩
end Rank
end Twin
