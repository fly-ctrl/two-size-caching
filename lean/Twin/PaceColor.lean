import Twin.PaceSlab

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

def Palette (A : Slab) (s : Finset A.Job) (f : A.Job → ℕ) :=
  (∀ i ∈ s, f i < A.c) ∧ ∀ i ∈ s, ∀ j ∈ s, f i=f j →
    ∀ t, A.live t i.val → A.live t j.val → i=j

theorem paint (g : A.Geometry) (s : Finset A.Job)
    (b : ∀ t : Fin A.T, (s.filter fun j => A.live t.val j.val).card ≤ A.c) :
    ∃ f, A.Palette s f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases z : s.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp z]
    exact ⟨fun _ => 0,by simp [Palette]⟩
  obtain ⟨i,hi,top⟩ := exists_max_image s g.start z
  obtain ⟨f,small,h⟩ := ih _ (erase_ssubset hi)
    fun t => (card_le_card (filter_subset_filter _ (erase_subset i s))).trans (b t)
  let u := s.filter fun j => A.live (g.start i) j.val
  have j0 : i∈u := mem_filter.mpr ⟨hi,g.first i⟩
  have l : ((u.erase i).image f).card < (range A.c).card := by
    rw [card_range]
    have p : u.card ≤ A.c := b ⟨_,g.left i⟩
    have v := card_pos.mpr ⟨i,j0⟩
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_erase_of_mem j0]
    omega
  obtain ⟨d,a,r⟩ := exists_mem_notMem_of_card_lt_card l
  have sep (j : A.Job) (hj : j∈s) (hn : j≠i) (e : f j=d)
      (t : ℕ) (x : A.live t i.val) (y : A.live t j.val) : False := by
    have m := (g.interval _ _).mp x
    have n := (g.interval _ _).mp y
    have o : j∈u :=
      mem_filter.mpr ⟨hj,(g.interval _ _).mpr ⟨top _ hj,m.1.trans_lt n.2⟩⟩
    exact r (mem_image.mpr ⟨j,mem_erase.mpr ⟨hn,o⟩,e⟩)
  refine ⟨fun j => if j=i then d else f j,?_,?_⟩
  · intro j hj
    dsimp only
    split
    · exact mem_range.mp a
    exact small _ (mem_erase.mpr ⟨by assumption,hj⟩)
  intro j hj k hk e t x y
  by_cases m : j=i
  · subst j
    by_cases n : k=i
    · exact n.symm
    simp only [if_neg n] at e
    exact (sep k hk n e.symm t x y).elim
  by_cases n : k=i
  · subst k
    simp only [if_neg m] at e
    exact (sep j hj m e t y x).elim
  simp only [if_neg m,if_neg n] at e
  exact h j (mem_erase.mpr ⟨m,hj⟩) k (mem_erase.mpr ⟨n,hk⟩) e t x y

def selected (p : A.Pick) := univ.filter fun j => p j=true
@[simp] theorem sel_iff (p : A.Pick) (j : A.Job) : j∈selected p ↔ p j=true := by
  simp [selected]

theorem palette (g : A.Geometry) {p : A.Pick} (e : A.Fits p) :
    ∃ f, A.Palette (selected p) f := by
  apply paint g
  intro t
  rw [selected,filter_filter,card_filter]
  refine le_trans ?_ (e t)
  apply sum_le_sum
  intro j _
  split
  next h => rw [h.1]; exact g.on _ _ h.2
  exact Nat.zero_le _

end Slab

end
end Twin.Pace
