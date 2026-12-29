import Twin.AmountReachAll

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {H z : ℕ}

theorem necessary (a : SourcePlan P s L C H x) {r}
    (g : (extend L s X Y).Fits r C) :
    rule s P (total s H X Y) ((extend L s X Y).value s r) := by
  obtain ⟨u,v⟩ := seq_fit a.actual.proper (finish_cert s X Y a.space).word g
  have e := a.actual.maxed _ u
  have t := a.losses _ u
  have m := finish_loses a.space _ v
  have o : (extend L s X Y).value s r=
      L.value s (r ∘ Sum.inl)+(finish s X Y).value s (r ∘ Sum.inr) := value_add ..
  refine ⟨⟨?_,value_sum _ _ _,?_⟩,?_⟩
  · rw [o]
    exact Nat.add_le_add e.1 m.1
  · rw [o]
    change allowed s (H+amount s X Y-_)
    rw [show H+amount s X Y-(L.value s (r ∘ Sum.inl)+(finish s X Y).value s (r ∘ Sum.inr))=
        H-L.value s (r ∘ Sum.inl)+(amount s X Y-(finish s X Y).value s (r ∘ Sum.inr)) by omega]
    exact t.add m.2
  rw [o]
  change _=H+amount s X Y → P
  have := (Gap.minimum s).1
  intro k
  exact e.2.resolve_left (by omega)

def found (L : Line I) (s : Spec) (C z : ℕ) :=
  ∃ p,L.Fits p C ∧ L.value s p=z

def stable (L : Line I) (s : Spec) (C z : ℕ) :=
  ∃ p a,L.Fits p C ∧ L.Fixed p C a ∧ L.value s p=z

def hitBill (W : Input I) (s : Spec) (b : Bool) (C B : ℕ) :=
  ∃ z,W.Run b C z ∧ W.cost s z=B

def stayBill (W : Input I) (s : Spec) (b : Bool) (C B : ℕ) :=
  ∃ z a,W.Run b C z ∧ W.Places b z C a ∧ W.cost s z=B

omit [Fintype I] in
theorem stationary {f} (a : Physical L p C f) : L.Fixed p C f := by
  refine ⟨fun i _ => a.cell i,?_⟩
  intro i j h u v l r
  rcases le_total (L.l i) (L.l j) with m|m
  · exact a.free (j,false) i j h (.inr ⟨⟨m,r⟩,u⟩) (.inl rfl)
  exact a.free (i,false) i j h (.inl rfl) (.inr ⟨⟨m,l⟩,v⟩)

theorem occupied (w : L.Word s) (g : holds L s C z) :
    stable L s C z ∧ Outcome.realizes w C (L.budget s z) := by
  obtain ⟨p,a,h,rfl⟩ := g
  refine ⟨⟨p,a,fit w h,stationary h,rfl⟩,_,_,h.execute w,?_⟩
  have m := w.bill (h.execute w true).1
  rw [w.hits_retain] at m
  unfold Line.budget
  omega

theorem costing (w : L.Word s) {b B} (g : hitBill w.input s b C B) :
    ∃ z,found L s C z ∧ B+z=2*L.allFees s := by
  obtain ⟨y,h,rfl⟩ := g
  exact ⟨_,⟨_,(w.optional_iff _).mp (Capsule.Board.weaker (w.project h)),rfl⟩,w.bill h⟩

end
end Twin.Amount
