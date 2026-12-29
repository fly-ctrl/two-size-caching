import Twin.Export

/-! The ordered endpoints also exist in the reverse direction for any raw word. -/
namespace Twin.Input
open Line

variable {I : Type} [Fintype I] {W : Input I} {s : Spec}

theorem Twice.represent (a : W.Twice s) :
    ∃ (L : Line I) (q : L.Word s), W = q.input := by
  rcases W with ⟨l,r,d⟩
  change (∀ i, s.size (d i)) ∧ ∀ i, ∃ u v : Fin l, u < v ∧
    ∀ t, r t = i ↔ t = u ∨ t = v at a
  choose u v h e using a.2
  let f : I × Bool → Fin l := fun p => if p.2 then v p.1 else u p.1
  have eq (p : I × Bool) : r (f p) = p.1 := by
    apply (e _ _).mpr
    unfold f
    split <;> simp
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ g
    have z : i = j := (eq (i,b)).symm.trans ((congrArg r g).trans (eq (j,c)))
    subst j
    have := h i
    cases b <;> cases c <;> simp [f] at g ⊢ <;> omega
  have sur : Function.Surjective f := by
    intro t
    rcases (e (r t) t).mp rfl with g|g
    · exact ⟨(r t,false),g.symm⟩
    · exact ⟨(r t,true),g.symm⟩
  have sz := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at sz
  change Line.length I = l at sz
  subst l
  let L : Line I := ⟨fun p => (f p).val,d⟩
  have q : L.Word s := ⟨h,fun p => (f p).isLt,fun _ _ g => inj (Fin.ext g),a.1⟩
  have same : r = q.req := by
    funext t
    obtain ⟨p,rfl⟩ := sur t
    exact (eq p).trans (q.req_slot p.1 p.2).symm
  exact ⟨L,q,congrArg (fun g => Input.mk _ g d) same⟩

theorem represented : W.Twice s ↔ ∃ (L : Line I) (q : L.Word s), W = q.input :=
  ⟨Twice.represent,by rintro ⟨L,q,rfl⟩; exact q.input_twice⟩

end Twin.Input
