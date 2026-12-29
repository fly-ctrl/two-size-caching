import Twin.RelayValid

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {W : Input I} {U : Input J}
    {p : I ≃ J} {s : Spec} {b : Bool} {C B : ℕ}

omit [Fintype I] [Fintype J] in
theorem positions (a : W.Same U p) {x : Inventory I} {y : Inventory J} {d : I → ℕ}
    (v : W.Places b x C d) (e : ∀ t i, y t (p i)=x t i) :
    U.Places b y C (d ∘ p.symm) := by
  have step (t : Fin U.len) (i : I) :
      U.needs b y t (p i) → W.needs b x (t.cast a.length.symm) i := by
    change (b=true ∧ p i=U.req t ∨ y (t.val+1) (p i)=true) →
      (b=true ∧ i=W.req (t.cast a.length.symm) ∨ x (t.val+1) i=true)
    simp only [e,a.atSlot (t.cast a.length.symm) t rfl,
      EmbeddingLike.apply_eq_iff_eq,imp_self]
  constructor
  · intro t i g
    obtain ⟨j,rfl⟩ := p.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,a.sizes]
    exact v.1 _ _ (step t j g)
  intro t i j ne f g
  obtain ⟨l,rfl⟩ := p.surjective i
  obtain ⟨k,rfl⟩ := p.surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply,a.sizes]
  exact v.2 _ _ _ (fun h => ne (congrArg p h)) (step _ _ f) (step _ _ g)

theorem static_push (a : W.Same U p) (h : W.Static s b C B) : U.Static s b C B := by
  obtain ⟨x,d,u,v,l⟩ := h
  obtain ⟨y,r,h,e⟩ := a.lift_bill s u
  exact ⟨y,d ∘ p.symm,r,positions a v e,h.le.trans l⟩

def placed (s : Spec) (b : Bool) (F : File) :=
  F.full s ∧ F.W.Twice s ∧ ∃ h : F.W.Ok,(F.W.input h).Static s b F.C F.Z

def storage (s : Spec) (b : Bool) := language (placed s b)

theorem record (d : Number I) (g : (File.mk (Wire.encode W d) C B).full s)
    (r : W.Twice s) (f : Bool) :
    let z := (File.mk (Wire.encode W d) C B).code
    (W.CacheYes s f C B ↔ caching s f z) ∧ (W.Static s f C B ↔ storage s f z) := by
  have v := Wire.twice r d
  have y := Wire.iff_cache W d s f C B
  dsimp only [caching,storage]
  rw [language_code,language_code]
  exact ⟨⟨fun t => ⟨g,v,y.mp t⟩,fun t => y.mpr t.2.2⟩,
    ⟨fun t => ⟨g,v,Wire.encode_ok _ _,static_push (Wire.same W d _) t⟩,
    fun ⟨_,_,u,e⟩ => static_push (Wire.same W d u).symm e⟩⟩

end
end Twin.Relay
