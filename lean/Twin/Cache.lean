import Twin.Line

/-!
A raw input knows only its request word and object sizes. State u is the cache
just before request u. On a forced request the service must be able to hold
the current page together with everything kept for the next state.
-/
namespace Twin
open Classical

structure Input (I : Type) where
  len : ℕ
  req : Fin len → I
  size : I → ℕ

abbrev Inventory (I : Type) := ℕ → I → Bool

namespace Input
variable {I : Type} [Fintype I] (W : Input I)

noncomputable def usage (forced : Bool) (x : Inventory I) (t : Fin W.len) :=
  ∑ i, if (forced = true ∧ i = W.req t) ∨ x (t.val+1) i = true then W.size i else 0

structure Run (forced : Bool) (C : ℕ) (x : Inventory I) : Prop where
  empty : ∀ i, x 0 i = false
  grow : ∀ (t : Fin W.len) (i : I), x (t.val+1) i = true →
    i = W.req t ∨ x t.val i = true
  space : ∀ t, W.usage forced x t ≤ C

def cost (s : Spec) (x : Inventory I) :=
  ∑ t : Fin W.len, if x t.val (W.req t) then 0 else s.fee (W.size (W.req t))

def CacheYes (s : Spec) (forced : Bool) (C budget : ℕ) :=
  ∃ x : Inventory I, W.Run forced C x ∧ W.cost s x ≤ budget

/-- An explicit conventional input restriction independent of a reduction. -/
def Twice (s : Spec) :=
  (∀ i, s.size (W.size i)) ∧
  ∀ i, ∃ u v : Fin W.len, u < v ∧ ∀ t, W.req t = i ↔ t = u ∨ t = v

end Input

namespace Line
variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {forced : Bool} {C : ℕ}
variable (a : L.Word s)

abbrev Word.input : Input I := ⟨length I, a.req, L.size⟩

theorem Word.input_twice : a.input.Twice s := by
  refine ⟨a.sizes, ?_⟩
  intro i
  refine ⟨a.slot (i,false), a.slot (i,true), a.order i, ?_⟩
  intro t
  change a.req t = i ↔ _
  rw [a.twice]
  rw [Fin.ext_iff, Fin.ext_iff]
  rfl

def hits (L : Line I) (x : Inventory I) := fun i => x (L.r i) i
def retain (L : Line I) (p : I → Bool) : Inventory I :=
  fun u i => if L.l i < u ∧ u ≤ L.r i then p i else false

theorem Word.hits_retain (a : L.Word s) (p : I → Bool) : L.hits (L.retain p) = p := by
  funext i
  simp [hits, retain, a.order i]

variable {x : Inventory I}

theorem Word.first_miss (q : a.input.Run forced C x) (i : I) (u : ℕ) (h : u ≤ L.l i) :
    x u i = false := by
  induction u with
  | zero => exact q.empty i
  | succ u ih =>
    have hu : u < length I :=
      lt_trans (show u < L.l i from h) (a.bound (i,false))
    by_cases he : x (u+1) i = true
    · rcases q.grow ⟨u,hu⟩ i he with g|g
      · have z : u = L.l i ∨ u = L.r i := (a.twice ⟨u,hu⟩ i).mp g.symm
        have := a.order i
        omega
      · have z : x u i = true := g
        rw [ih (by omega)] at z
        contradiction
    exact Bool.eq_false_iff.mpr he

theorem Word.persist (q : a.input.Run forced C x) (i : I) (hit : L.hits x i = true)
    (v : ℕ) (hv : L.active v i) : x (v+1) i = true := by
  have back : ∀ u, v+1 ≤ u → u ≤ L.r i → x u i = true → x (v+1) i = true := by
    intro u lo
    induction u, lo using Nat.le_induction with
    | base => exact fun _ => id
    | succ u lo ih =>
      intro hi h
      have hu : u < length I := lt_trans (show u < L.r i from hi) (a.bound (i,true))
      rcases q.grow ⟨u,hu⟩ i h with g|g
      · have z : u = L.l i ∨ u = L.r i := (a.twice ⟨u,hu⟩ i).mp g.symm
        have := hv.1
        omega
      exact ih (by omega) g
  exact back (L.r i) hv.2 le_rfl hit

def allFees (L : Line I) (s : Spec) := ∑ i, s.fee (L.size i)
def budget (L : Line I) (s : Spec) (Z : ℕ) := 2 * L.allFees s - Z

theorem Word.bill (q : a.input.Run forced C x) :
    a.input.cost s x + L.value s (L.hits x) = 2 * L.allFees s := by
  let f := fun t : Fin (length I) =>
    if x t.val (a.req t) then 0 else s.fee (L.size (a.req t))
  change (∑ t, f t) + L.value s (L.hits x) = _
  rw [← Equiv.sum_comp a.slot f, Fintype.sum_prod_type]
  unfold value allFees
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have g := a.first_miss q i (L.l i) le_rfl
  dsimp only [f]
  rw [a.req_slot, a.req_slot]
  change (if x (L.r i) i then 0 else s.fee (L.size i)) +
      (if x (L.l i) i then 0 else s.fee (L.size i)) +
      (if x (L.r i) i then s.fee (L.size i) else 0) = _
  rw [g]
  cases x (L.r i) i <;> simp <;> omega

theorem Word.enough (q : a.input.Run forced C x) (Z : ℕ) (ne : Nonempty I) :
    a.input.cost s x ≤ L.budget s Z ↔ Z ≤ L.value s (L.hits x) := by
  have h := a.bill q
  have le : L.value s (L.hits x) ≤ L.allFees s := by
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  obtain ⟨j⟩ := ne
  have pj : 0 < s.fee (L.size j) := by
    unfold Spec.fee
    split
    · exact s.hca
    · exact s.hcb
  have pos : 0 < L.allFees s :=
    lt_of_lt_of_le pj (Finset.single_le_sum (f:=fun i => s.fee (L.size i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  unfold budget
  omega

/-- At the event of a forced request its own size is charged exactly once. -/
noncomputable def service (L : Line I) (forced : Bool) (p : I → Bool) (e : I × Bool) :=
  ∑ i, if (forced = true ∧ i = e.1) ∨ (L.active (L.atTime e) i ∧ p i = true)
    then L.size i else 0

def Possible (L : Line I) (forced : Bool) (p : I → Bool) (C : ℕ) :=
  ∀ e, L.service forced p e ≤ C

theorem Word.project (q : a.input.Run forced C x) : L.Possible forced (L.hits x) C := by
  rintro ⟨j,b⟩
  apply le_trans _ (q.space (a.slot (j,b)))
  unfold service Input.usage
  apply Finset.sum_le_sum
  intro i _
  change (if (forced = true ∧ i = j) ∨ _ then L.size i else 0) ≤
    (if (forced = true ∧ i = a.req (a.slot (j,b))) ∨ x (L.atTime (j,b)+1) i = true
    then L.size i else 0)
  rw [a.req_slot]
  split
  · next h =>
      apply le_of_eq
      symm
      apply if_pos
      exact h.imp_right fun g => a.persist q i g.2 _ g.1
  · exact Nat.zero_le _

theorem Word.inject {p : I → Bool} (q : L.Possible forced p C) :
    a.input.Run forced C (L.retain p) := by
  constructor
  · intro i
    simp [retain]
  · intro t i hi
    change i = a.req t ∨ _
    by_cases g : t.val = L.l i
    · exact Or.inl ((a.twice t i).mpr (.inl g)).symm
    right
    simp only [retain] at hi ⊢
    split_ifs at * <;> omega
  · intro t
    change (∑ i, if (forced = true ∧ i = a.req t) ∨ L.retain p (t.val+1) i = true
        then L.size i else 0) ≤ C
    obtain ⟨⟨j,b⟩,rfl⟩ := a.slot.surjective t
    rw [a.req_slot]
    apply le_trans _ (q (j,b))
    apply Finset.sum_le_sum
    intro i _
    change (if (forced = true ∧ i = j) ∨ L.retain p (L.atTime (j,b)+1) i = true
        then L.size i else 0) ≤ _
    have ex (u : ℕ) : L.retain p (u+1) i = true ↔ L.active u i ∧ p i = true := by
      simp only [retain, active]
      grind
    simp only [ex, le_refl]

theorem Word.cache_iff (ne : Nonempty I) (forced : Bool) (C Z : ℕ) :
    a.input.CacheYes s forced C (L.budget s Z) ↔
    ∃ p, L.Possible forced p C ∧ Z ≤ L.value s p := by
  constructor
  · rintro ⟨x,q,h⟩
    exact ⟨L.hits x,a.project q,(a.enough q Z ne).mp h⟩
  · rintro ⟨p,q,h⟩
    have g := a.inject q
    refine ⟨L.retain p,g,(a.enough g Z ne).mpr ?_⟩
    rw [a.hits_retain]
    exact h

end Line
end Twin
