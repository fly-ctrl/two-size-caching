import Twin.DirectRule

namespace Twin.Direct
open Finset

namespace Page
variable {I : Type} [Fintype I] {L : Line I} {c : ℕ}
variable (a : Page L) {p : I → Bool} {d : I → Fin c}
include a
theorem overlap (u : check L p d) {i j} (ne : i≠j) (ei : p i=true) (ej : p j=true)
    (l : L.l i<L.r j) (r : L.l j<L.r i) : d i≠d j := by
  rcases lt_trichotomy (L.l i) (L.l j) with h|h|h
  · exact u i ei j false h r
  · exact (ne (congrArg Prod.fst
      (a.order.unique (show L.atTime (i,false)=L.atTime (j,false) from h)))).elim
  exact (u j ej i false h l).symm

theorem noOther (u : check L p d) {i j} (ne : i≠j) (e : p i=true)
    (t : Fin a.order.input.len) (g : L.covers i t.val) (h : j=a.order.req t) :
    d i≠d j := by
  obtain ⟨⟨v,b⟩,rfl⟩ := a.order.slot.surjective t
  rw [a.order.req_slot] at h
  subst v
  have ll : L.l i ≠ L.atTime (j,b) := fun w => ne
    (congrArg Prod.fst (a.order.unique (show L.atTime (i,false)=_ from w)))
  have rr : L.atTime (j,b) ≠ L.r i := fun w => ne
    (congrArg Prod.fst (a.order.unique (show L.atTime (j,b)=L.atTime (i,true) from w)).symm)
  exact u i e j b (lt_of_le_of_ne g.1 ll) (lt_of_le_of_ne g.2 rr)

theorem separate (u : check L p d) (t : Fin a.order.input.len) (i j : I)
    (ne : i≠j) (ei : a.order.input.needs true (L.retain p) t i)
    (ej : a.order.input.needs true (L.retain p) t j) : d i≠d j := by
  obtain ⟨s,b⟩ := a.order.served ei
  obtain ⟨r,f⟩ := a.order.served ej
  rcases b with hi|⟨_,hi⟩ <;> rcases f with hj|⟨_,hj⟩
  · exact a.overlap u ne hi hj (Line.shared a.order s r) (Line.shared a.order r s)
  · exact a.noOther u ne hi t s ((a.order.twice _ _).mpr hj).symm
  · exact (a.noOther u ne.symm hj t r ((a.order.twice _ _).mpr hi).symm).symm
  exact (ne (((a.order.twice t i).mpr hi).symm.trans ((a.order.twice t j).mpr hj))).elim

theorem execute (u : check L p d) :
    a.order.input.Run true c (L.retain p) ∧
    a.order.input.Places true (L.retain p) c (fun i => (d i).val) := by
  classical
  constructor
  · apply a.order.inject
    rintro ⟨j,b⟩
    let t := a.order.slot (j,b)
    let S := univ.filter (fun i => i=j ∨ L.active (L.atTime (j,b)) i ∧ p i=true)
    have m (i) (h : i∈S) : a.order.input.needs true (L.retain p) t i := by
      rcases (mem_filter.mp h).2 with e|⟨⟨l,r⟩,k⟩
      · exact e ▸ a.need j b
      · right
        change L.retain p (L.atTime (j,b)+1) i=true
        rw [Line.retain,if_pos ⟨by omega,by omega⟩,k]
    have g : Set.InjOn d (S : Set I) :=
      fun i e j f l => by_contra fun ne => (a.separate u t i j ne (m i e) (m j f)) l
    have z := card_le_univ (S.image d)
    rw [card_image_of_injOn g,Fintype.card_fin] at z
    simpa [Line.service,a.size,S] using z
  constructor
  · intro t i _
    change L.size i ∣ (d i).val ∧ (d i).val + L.size i ≤ c
    rw [a.size]
    exact ⟨one_dvd _,(d i).isLt⟩
  intro t i j ne ei ej
  change Apart (d i).val (L.size i) (d j).val (L.size j)
  rw [a.size,a.size]
  have h := a.separate u t i j ne ei ej
  unfold Apart
  omega
end Page

end Twin.Direct
