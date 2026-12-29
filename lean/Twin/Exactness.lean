import Twin.ForcedLP

/-!
An explicit optimum even on NO instances. The input graph can always be
enlarged by universal vertices when k ≥ 2. The supplied coordinates are
0 or a units on original intervals, and b on guards.
-/
namespace Twin
noncomputable section
open Line Sequence
namespace Reduction
variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

def activeSet (h : k*s.m ≤ n) : Finset (Fin n) :=
  Finset.univ.image (fun i : Fin (k*s.m) => i.castLE h)

theorem card_active (h : k*s.m ≤ n) : (activeSet s k h).card = k*s.m := by
  have e : Function.Injective (fun i : Fin (k*s.m) => i.castLE h) :=
    fun _ _ g => Fin.ext (congrArg (fun j : Fin n => j.val) g)
  rw [activeSet, Finset.card_image_of_injective _ e, Finset.card_univ, Fintype.card_fin]

def offered (h : k*s.m ≤ n) :=
  (net s G k).ticket (Track.mask s 0 (tests s G k)) s (activeSet s k h)

theorem offered_shape (h : k*s.m ≤ n) (i : (net s G k).Id) :
    offered s G k h i = 0 ∨ offered s G k h i = (s.a:ℝ) := by
  unfold offered Net.ticket
  split <;> simp

theorem offered_opt (h : k*s.m ≤ n) :
    (path s G k).opt s ((path s G k).LP (cap s k)) (target s G k) (offered s G k h) := by
  have empty := blank_mem s G k
  have tracks := Track.tracks s 0 (tests s G k)
  have anchor := Track.anchor s 0 _ empty
  have c : (activeSet s k h).card * s.a = cap s k := by
    rw [card_active, Nat.mul_assoc, Nat.mul_comm s.m, s.a_mul_m, cap]
  exact tracks.optimum (valid s G k) (by omega) anchor _ c (target_eq s G k)

theorem offered_forced_opt (h : k*s.m ≤ n) :
    let P := (path s G k).pad s
    P.opt s (P.forcedLP (cap s k + s.b)) (target s G k + guardValue (net s G k).Id s)
      (fill s (offered s G k h)) :=
  (word s G k).opt_pad (offered_opt s G k h)

/-- Attainment uses actual Boolean subsets, stated directly against a real LP optimum. -/
theorem exact_path (h : k*s.m ≤ n) :
    let L := path s G k
    G.Independent k ↔ ∃ p, L.LP (cap s k) (L.units p) ∧
      L.profit s (L.units p) = L.profit s (offered s G k h) := by
  dsimp only
  rw [graph_path,PathYes]
  apply exists_congr
  intro p
  rw [Line.binary,(word s G k).binary_profit, (offered_opt s G k h).2.1, Nat.cast_inj]
  apply and_congr_right
  intro fit
  have le : (path s G k).value s p ≤ target s G k :=
    ceiling s G k ((valid s G k).split_fit p |>.mpr fit)
  exact ⟨fun hi => le_antisymm le hi,fun e => e.ge⟩

theorem exact_forced (h : k*s.m ≤ n) (hn : 0 < n) :
    let P := (path s G k).pad s
    G.Independent k ↔ ∃ p, P.forcedLP (cap s k+s.b) (P.units p) ∧
      P.profit s (P.units p) = P.profit s (fill s (offered s G k h)) := by
  dsimp only
  have a := (word s G k).expanded
  have ne : Nonempty (More (net s G k).Id) := (nonempty s G k hn).map Sum.inl
  rw [(graph_forced s G k hn).2]
  unfold forcedInput forcedBudget
  rw [a.cache_iff ne]
  apply exists_congr
  intro p
  have o := offered_forced_opt s G k h
  rw [o.2.1]
  apply Iff.intro
  · rintro ⟨hp,hi⟩
    have f := (((path s G k).pad s).forced_binary p _).mpr hp
    refine ⟨f,le_antisymm (o.2.2 _ f) ?_⟩
    rw [a.binary_profit]
    exact Nat.cast_le.mpr hi
  · rintro ⟨hp,e⟩
    rw [a.binary_profit,Nat.cast_inj] at e
    exact ⟨(((path s G k).pad s).forced_binary p _).mp hp,e.ge⟩

end Reduction

namespace Graph
variable {n m : ℕ} (G : Graph n)

def enlarge (m : ℕ) : Graph m := fun i j =>
  if hi : i.val < n then
    if hj : j.val < n then G ⟨i.val,hi⟩ ⟨j.val,hj⟩ else true
  else true

theorem lifted (h : n ≤ m) (i j : Fin n) :
    G.enlarge m (i.castLE h) (j.castLE h) = G i j := by
  simp [enlarge]

theorem enlarge_iff (h : n ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    G.Independent k ↔ (G.enlarge m).Independent k := by
  let f := fun i : Fin n => i.castLE h
  have inj : Function.Injective f := fun _ _ g => Fin.ext (congrArg (fun j : Fin m => j.val) g)
  constructor
  · rintro ⟨S,card,ok⟩
    refine ⟨S.image f, by rw [Finset.card_image_of_injective _ inj,card], ?_⟩
    intro i j lt adj hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact ok x y lt ((G.lifted h x y).symm.trans adj) hx hy
  · rintro ⟨S,card,ok⟩
    have small (i : Fin m) (hi : i ∈ S) : i.val < n := by
      by_contra! g
      have sub : S ⊆ {i} := by
        intro j hj
        rw [Finset.mem_singleton]
        rcases lt_trichotomy i j with lt|eq|lt
        · exact (ok i j lt (by simp [enlarge,not_lt.mpr g]) hi hj).elim
        · exact eq.symm
        · have adj : G.enlarge m j i = true := by
            unfold enlarge
            split <;> simp [not_lt.mpr g]
          exact (ok j i lt adj hj hi).elim
      have := Finset.card_le_card sub
      rw [Finset.card_singleton,card] at this
      omega
    let R := Finset.univ.filter fun i : Fin n => f i ∈ S
    have eq : R.image f = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro hi
        let j : Fin n := ⟨i.val,small i hi⟩
        have e : f j = i := Fin.ext rfl
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ hi⟩,e⟩
    refine ⟨R,?_,?_⟩
    · rw [← Finset.card_image_of_injective _ inj,eq,card]
    intro i j lt a hi hj
    exact ok (f i) (f j) lt ((G.lifted h i j).trans a)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem enlarge_size (s : Spec) : n ≤ n*s.m :=
  (Nat.mul_one n).symm.le.trans (Nat.mul_le_mul_left n s.m_pos)

end Graph
end
end Twin
