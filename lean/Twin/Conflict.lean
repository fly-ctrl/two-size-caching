import Twin.Slots
namespace Twin.Layout
open Row
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] {n : ℕ} (D : Layout I V n)

def Meet (t : ℕ) (p q : Fin n) :=
  ∃ i x j y, D.loc t i x = p ∧ D.loc t j y = q ∧ i ≠ j ∧
    D.allow t i x j y = true ∧ D.allow t j y i x = true

instance (t : ℕ) (p q : Fin n) : Decidable (D.Meet t p q) := by
  unfold Meet
  infer_instance

def graph (t : ℕ) : Graph n := fun p q => !(decide (D.Meet t p q))

variable {D} {t : ℕ} {S : Finset (Fin n)} {p q : Fin n} {f : I → V}

omit [Fintype V] [DecidableEq I] in
theorem Meet.swap (a : D.Meet t p q) : D.Meet t q p := by
  obtain ⟨i,x,j,y,h,g,ne,l,r⟩ := a
  exact ⟨j,y,i,x,g,h,ne.symm,r,l⟩

theorem meet (h : (D.graph t).Free S) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
    D.Meet t p q := by
  rcases lt_or_gt_of_ne ne with a|a
  · by_contra u
    exact h p q a (by simp [graph,u]) hp hq
  · apply Meet.swap
    by_contra u
    exact h q p a (by simp [graph,u]) hq hp

theorem free (a : D.Valid t f) : (D.graph t).Free (D.select t f) := by
  intro p q lt bad hp hq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  have v : D.Meet t (D.loc t i (f i)) (D.loc t j (f j)) :=
    ⟨i,f i,j,f j,rfl,rfl,ne,a i j ne,a j i ne.symm⟩
  simp [graph,v] at bad

theorem recover (many : 1 < Fintype.card I) (c : S.card = Fintype.card I)
    (a : (D.graph t).Free S) : ∃ f, D.Valid t f ∧ S = D.select t f := by
  have card : Fintype.card S = Fintype.card I := (Fintype.card_coe S).trans c
  have active : ∀ p : S, ∃ z : I × V, D.loc t z.1 z.2 = p.val := by
    intro p
    obtain ⟨q,ne⟩ := Fintype.exists_ne_of_one_lt_card (card.symm ▸ many : 1 < Fintype.card S) p
    obtain ⟨i,x,_,_,e,_⟩ := meet a p.property q.property (fun h => ne (Subtype.ext h.symm))
    exact ⟨(i,x),e⟩
  choose w hw using active
  have clean (p q : S) (ne : p ≠ q) :
      (w p).1 ≠ (w q).1 ∧ D.allow t (w p).1 (w p).2 (w q).1 (w q).2 = true := by
    obtain ⟨i,x,j,y,u,v,d,g,_⟩ := meet a p.property q.property (fun h => ne (Subtype.ext h))
    obtain ⟨h1,h2⟩ := D.unique ((hw p).trans u.symm)
    obtain ⟨h3,h4⟩ := D.unique ((hw q).trans v.symm)
    rw [h1,h2,h3,h4]
    exact ⟨d,g⟩
  let e : S ≃ I := Equiv.ofBijective (fun p => (w p).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun p q eq => by_contra fun ne => (clean p q ne).1 eq,card⟩)
  let f := fun i => (w (e.symm i)).2
  refine ⟨f,?_,?_⟩
  · intro i j ne
    obtain ⟨p,rfl⟩ := e.surjective i
    obtain ⟨q,rfl⟩ := e.surjective j
    simp only [f,Equiv.symm_apply_apply]
    exact (clean p q (fun h => ne (congrArg e h))).2
  · have source (p : S) : D.loc t (e p) (f (e p)) = p.val := by
      simp only [f,Equiv.symm_apply_apply]
      exact hw p
    ext p
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨e ⟨p,h⟩,Finset.mem_univ _,source ⟨p,h⟩⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨q,rfl⟩ := e.surjective i
      rw [source]
      exact q.property

end Twin.Layout
