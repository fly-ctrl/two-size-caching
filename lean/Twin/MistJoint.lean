import Twin.MistVolume

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {s : Spec} {N M : Net} {w C t u z : ℕ}
    (a : N.Good s w t u) (b : M.Good s w u z)
    (tu : t<u) (uz : u<z)

include b tu in
theorem begin_sum (f : Vector (N.plus M)) (r) :
    incoming (N.plus M) f t r = incoming N (f ∘ Sum.inl) t r := by
  rw [stack_in,no_in b _ _ _ (.inl tu),add_zero]

include a uz in
theorem end_sum (f : Vector (N.plus M)) (r) :
    outgoing (N.plus M) f z r = outgoing M (f ∘ Sum.inr) z r := by
  rw [stack_out,no_out a _ _ _ (.inr uz),zero_add]

include a b in
theorem Saturated.join {x : Vector N} {y : Vector M}
    (p : Saturated N x C t u) (q : Saturated M y C u z)
    (m : ∀ r,incoming M y u r≤outgoing N x u r) :
    Saturated (N.plus M) (Sum.elim x y) C t z := by
  let f : Vector (N.plus M) := Sum.elim x y
  have l : f ∘ Sum.inl=x := rfl
  have h : f ∘ Sum.inr=y := rfl
  change Saturated _ f _ _ _
  constructor
  · intro d g k
    rw [stack,l,h]
    rcases lt_or_ge d u with e|e
    · rw [blank b _ _ (.inl e),add_zero,p.daily d g e]
    rw [blank a _ _ (.inr e),zero_add,q.daily d e k]
  intro d g k r
  rw [stack_in,stack_out,l,h]
  rcases lt_trichotomy d u with e|e|e
  · rw [no_in b _ _ _ (.inl e),no_out b _ _ _ (.inl e.le),add_zero,add_zero]
    exact p.swing d g e r
  · subst d
    rw [no_in a _ _ _ (.inr le_rfl),no_out b _ _ _ (.inl le_rfl),zero_add,add_zero]
    exact m r
  rw [no_in a _ _ _ (.inr e.le),no_out a _ _ _ (.inr e),zero_add,zero_add]
  exact q.swing d e k r

include a b tu uz in
theorem Delta.split {h f : Vector (N.plus M)} (p : Delta (N.plus M) h f t z) :
    Delta N (h ∘ Sum.inl) (f ∘ Sum.inl) t u ∧
    Delta M (h ∘ Sum.inr) (f ∘ Sum.inr) u z ∧
    ∀ r,incoming M (h ∘ Sum.inr) u r=outgoing N (h ∘ Sum.inl) u r →
      incoming M (f ∘ Sum.inr) u r=outgoing N (f ∘ Sum.inl) u r := by
  refine ⟨⟨fun i => p.fixed (.inl i),?_⟩,⟨fun i => p.fixed (.inr i),?_⟩,?_⟩
  · intro d g k r
    simpa only [stack_in,stack_out,no_in b _ _ _ (.inl k),no_out b _ _ _ (.inl k.le),add_zero]
      using p.tie d g (k.trans uz) r
  · intro d g k r
    simpa only [stack_in,stack_out,no_in a _ _ _ (.inr g.le),no_out a _ _ _ (.inr g),zero_add]
      using p.tie d (tu.trans g) k r
  intro r
  simpa only [stack_in,stack_out,no_in a _ _ _ (.inr le_rfl),
    no_out b _ _ _ (.inl le_rfl),zero_add,add_zero] using p.tie u tu uz r

end
end Twin.Mist
