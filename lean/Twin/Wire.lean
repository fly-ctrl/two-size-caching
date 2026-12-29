import Twin.Main

/-!
The observable output consists of two ordinary lists of natural numbers.
Verify changes of identity type directly on inventories and bills.
-/
namespace Twin

variable {I J : Type}

namespace Input

structure Same (W : Input I) (U : Input J) (p : I ≃ J) : Prop where
  length : W.len = U.len
  sizes : ∀ i, U.size (p i) = W.size i
  atSlot : ∀ (u : Fin W.len) (t : Fin U.len), u.val = t.val → U.req t = p (W.req u)

namespace Same
variable {W : Input I} {U : Input J} {p : I ≃ J}
variable (a : W.Same U p)

include a

theorem symm : U.Same W p.symm := by
  refine ⟨a.length.symm, ?_, ?_⟩
  · intro i
    simpa using (a.sizes (p.symm i)).symm
  · intro u t e
    rw [a.atSlot t u e.symm,Equiv.symm_apply_apply]

theorem twice {s : Spec} (q : W.Twice s) : U.Twice s := by
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [a.sizes]
    exact q.1 i
  intro j
  obtain ⟨i,rfl⟩ := p.surjective j
  obtain ⟨x,y,lt,h⟩ := q.2 i
  refine ⟨x.cast a.length,y.cast a.length,lt,?_⟩
  intro t
  rw [a.atSlot (t.cast a.length.symm) t rfl,EmbeddingLike.apply_eq_iff_eq,h]
  simp [Fin.ext_iff]

variable [Fintype I] [Fintype J]

theorem lift_bill (s : Spec) {f : Bool} {C : ℕ} {x : Inventory I} (b : W.Run f C x) :
    ∃ y, U.Run f C y ∧ U.cost s y = W.cost s x ∧ ∀ t i, y t (p i) = x t i := by
  let y : Inventory J := fun u j => x u (p.symm j)
  have eq (u : ℕ) (i : I) : y u (p i) = x u i := by simp [y]
  refine ⟨y,⟨?_,?_,?_⟩,?_,eq⟩
  · intro j
    exact b.empty _
  · intro t j h
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [eq] at h
    rw [a.atSlot (t.cast a.length.symm) t rfl,eq]
    exact (b.grow (t.cast a.length.symm) i h).imp_left (congrArg p)
  · intro t
    apply le_of_eq_of_le _ (b.space (t.cast a.length.symm))
    unfold usage
    rw [← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro i _
    rw [a.atSlot (t.cast a.length.symm) t rfl,eq,a.sizes]
    classical
    apply if_congr _ rfl rfl
    exact or_congr (and_congr_right fun _ => p.injective.eq_iff) Iff.rfl
  · unfold cost
    rw [← Equiv.sum_comp (finCongr a.length)]
    apply Finset.sum_congr rfl
    intro u _
    rw [a.atSlot u (finCongr a.length u) rfl,eq,a.sizes]
    rfl

theorem preserve_bill (s : Spec) {f : Bool} {C : ℕ} {x : Inventory I} (b : W.Run f C x) :
    ∃ y, U.Run f C y ∧ U.cost s y = W.cost s x := by
  obtain ⟨y,h,e,_⟩ := a.lift_bill s b
  exact ⟨y,h,e⟩

theorem push {s : Spec} {f : Bool} {C K : ℕ} (q : W.CacheYes s f C K) :
    U.CacheYes s f C K := by
  obtain ⟨x,b,v⟩ := q
  obtain ⟨y,g,h⟩ := a.preserve_bill s b
  exact ⟨y,g,h.le.trans v⟩

theorem iff_cache (s : Spec) (f : Bool) (C K : ℕ) :
    W.CacheYes s f C K ↔ U.CacheYes s f C K :=
  ⟨a.push,a.symm.push⟩

end Same
end Input

structure Wire where
  sizes : List ℕ
  trace : List ℕ
  deriving Repr, DecidableEq

namespace Wire
variable [Fintype I]
def Ok (w : Wire) := ∀ i ∈ w.trace, i < w.sizes.length

def input (w : Wire) (b : w.Ok) : Input (Fin w.sizes.length) where
  len := w.trace.length
  req t := ⟨w.trace.get t,b _ (List.get_mem _ _)⟩
  size := w.sizes.get

def Twice (w : Wire) (s : Spec) := ∃ b : w.Ok, (w.input b).Twice s

def CacheYes (w : Wire) (s : Spec) (f : Bool) (C K : ℕ) :=
  ∃ b : w.Ok, (w.input b).CacheYes s f C K

def encode (W : Input I) (c : Number I) : Wire :=
  ⟨List.ofFn (fun j => W.size (c.bij.symm j)), List.ofFn (fun t => c.code (W.req t))⟩

theorem encode_ok (W : Input I) (c : Number I) : (encode W c).Ok := by
  intro i h
  simp only [encode,List.mem_ofFn] at h
  obtain ⟨t,rfl⟩ := h
  simp only [encode,List.length_ofFn]
  exact c.bound _

theorem length_sizes (W : Input I) (c : Number I) :
    Fintype.card I = (encode W c).sizes.length := by simp [encode]

theorem same (W : Input I) (c : Number I) (b : (encode W c).Ok) :
    W.Same ((encode W c).input b) (c.bij.trans (finCongr (length_sizes W c))) := by
  constructor
  · simp [encode,input]
  · intro i
    simp [input,encode,List.get_eq_getElem]
    change W.size (c.bij.symm (c.bij i)) = W.size i
    rw [Equiv.symm_apply_apply]
  · intro u t e
    apply Fin.ext
    change Fin (List.ofFn (fun t => c.code (W.req t))).length at t
    change (List.ofFn (fun t => c.code (W.req t))).get t = c.code (W.req u)
    rw [List.get_eq_getElem,List.getElem_ofFn]
    exact congrArg (fun t => c.code (W.req t)) (Fin.ext e.symm)

theorem twice {W : Input I} {s : Spec} (q : W.Twice s) (c : Number I) :
    (encode W c).Twice s :=
  ⟨encode_ok W c,(same W c _).twice q⟩

theorem iff_cache (W : Input I) (c : Number I) (s : Spec) (f : Bool) (C K : ℕ) :
    W.CacheYes s f C K ↔ (encode W c).CacheYes s f C K :=
  ⟨fun h => ⟨encode_ok W c,(same W c _).push h⟩,
    fun ⟨b,h⟩ => (same W c b).symm.push h⟩

end Wire
end Twin
