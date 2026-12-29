import Twin.DirectPanel

namespace Twin.Direct
open Finset

open Clock
variable {I : Type} [Fintype I] {T : Trace I} {k v : ℕ}
  {p : I → Bool} {d : I → Slot k}

def touching (T : Trace I) (r : ℕ) (i : I) :=
  T.stamp (i,false) ≤ r ∧ r < T.stamp (i,true)

theorem clique (g : check T.line p d) (r : ℕ) (S : Finset I)
    (h : ∀ i∈S,p i=true ∧ touching T r i) : Set.InjOn d (S : Set I) := by
  intro i e j f z
  obtain ⟨ei,x,y⟩ := h i e
  obtain ⟨ej,u,w⟩ := h j f
  exact by_contra fun ne => T.page.overlap g ne ei ej
    (T.earlier (x.trans_lt w)) (T.earlier (u.trans_lt y)) z

namespace Panel
variable (P : Panel T k v)

theorem local_live (j) : touching T (mark k v (k+2)) (P.atId j) := by
  rw [touching,P.starts,P.stops]
  unfold mark openAt closeAt
  split_ifs <;> omega

def wide (i : I) := T.stamp (i,false)=mark k v (hole k false) ∧
    mark k v (gap k-1)<T.stamp (i,true)

theorem across (g : check T.line p d) {i}
    (a : wide (v:=v) (k:=k) (T:=T) i) (e : p i=true) (j) :
    d i≠d (P.atId j) := by
  apply T.sees g e true
  · rw [a.1,P.stops]
    exact Nat.add_lt_add_left (left _) _
  · rw [P.stops]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_sub_one_of_lt (inRange j)) _) a.2

theorem charge (g : check T.line p d) (S : Finset I)
    (h : ∀ i∈S,p i=true ∧ ((∃ j,P.atId j=i) ∨ wide (v:=v) (k:=k) (T:=T) i)) :
    S.card ≤ k+1+if (∀ j,p (P.atId j)=true) then 1 else 0 := by
  have q : Set.InjOn d (S : Set I) := by
    apply clique g (mark k v (k+2))
    intro i m
    obtain ⟨a,l⟩ := h i m
    refine ⟨a,?_⟩
    rcases l with ⟨j,rfl⟩|⟨l,r⟩
    · exact P.local_live j
    rw [touching,l]
    exact ⟨Nat.add_le_add_left (by simp [hole]) _,
      lt_of_le_of_lt (Nat.add_le_add_left (by unfold gap; omega) _) r⟩
  have b := card_le_univ (S.image d)
  rw [card_image_of_injOn q,Fintype.card_fin] at b
  split
  · exact b
  next w =>
    obtain ⟨j,f⟩ := not_forall.mp w
    have drop : d (P.atId j) ∉ S.image d := by
      intro m
      obtain ⟨i,y,z⟩ := mem_image.mp m
      obtain ⟨e,l⟩ := h i y
      rcases l with ⟨r,rfl⟩|a
      · exact P.cross g e (j:=j) (fun k => f (k ▸ e)) z
      exact P.across g a e _ z
    have x := card_lt_card (ssubset_iff_of_subset (subset_univ (S.image d)) |>.mpr
      ⟨_,mem_univ _,drop⟩)
    rw [card_image_of_injOn q,card_univ,Fintype.card_fin] at x
    omega
end Panel

end Twin.Direct
