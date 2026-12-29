import Twin.Classify
import Twin.Bijection

namespace Twin.Gap
noncomputable section
open Line

/-- An observed cost difference with an LP-optimal whole inventory history. -/
def CostDiff (s : Spec) (f : Bool) (δ : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (L : Line I) (a : L.Word s) (C : ℕ) (x y : Inventory I),
    a.input.Twice s ∧ a.input.Run f C x ∧ a.input.Run f C y ∧
    a.input.cost s y = a.input.cost s x + δ ∧
    ∀ z, L.relax f C z → L.profit s z + a.input.cost s x ≤ ((2 * L.allFees s:ℕ):ℝ)

variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {f : Bool} {δ C : ℕ} {R F : I → Bool}

theorem realize_cost (a : L.Word s) (p : L.Possible f R C) (q : L.Possible f F C)
    (e : L.value s R = L.value s F + δ) (b : ∀ z, L.relax f C z → L.profit s z ≤ L.value s R) :
    CostDiff s f δ := by
  have u := a.inject p
  have v := a.inject q
  have i := a.bill u
  have j := a.bill v
  rw [a.hits_retain] at i j
  refine ⟨I,_,L,a,C,_,_,a.input_twice,u,v,by omega,?_⟩
  intro z h
  rw [← i,Nat.cast_add,add_comm]
  exact add_le_add_right (b z h) _

def put (R : I → Bool) : More I → Bool := Sum.elim R (fun _ => true)

theorem paid (L : Line I) (s : Spec) (R : I → Bool) :
    (L.pad s).value s (put R) = L.value s R + guardValue I s := by
  rw [pad_value]
  have a : put R ∘ Sum.inl = R := rfl
  have b (t) : put R (.inr t) = true := rfl
  simp only [a,b,↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,guardValue]

theorem reach (a : L.Word s) (p : L.Fits R C) (q : L.Fits F C)
    (e : L.value s R = L.value s F + δ) (b : ∀ z, L.LP C z → L.profit s z ≤ L.value s R) :
    CostDiff s false δ ∧ CostDiff s true δ := by
  refine ⟨realize_cost a ((a.optional_iff _).mpr p) ((a.optional_iff _).mpr q) e b,?_⟩
  apply realize_cost a.expanded ((a.forced_iff (put R)).mpr p)
    ((a.forced_iff (put F)).mpr q)
  · rw [paid,paid,e,add_right_comm]
  · intro z h
    obtain ⟨low,box⟩ := a.product.mp h
    rw [pad_profit,paid,Nat.cast_add]
    apply add_le_add (b _ low)
    calc
      _ ≤ ∑ _t : Fin (length I), (s.cb:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        have hb := Nat.cast_pos (α:=ℝ) |>.mpr s.hb
        rw [div_le_iff₀ hb,mul_comm (s.cb:ℝ)]
        exact mul_le_mul_of_nonneg_right (box t).2 (by positivity)
      _ = _ := by simp [guardValue]

theorem cost_iff (s : Spec) (f : Bool) (h : 0 < δ) :
    Spectrum s δ ↔ CostDiff s f δ := by
  constructor
  · intro a
    obtain ⟨_,_,_,_,g,p,q,e,b⟩ := (characterize s h).mp a
    obtain ⟨c,d⟩ := reach g p q e b
    cases f
    · exact c
    exact d
  · rintro ⟨I,inst,L,a,C,x,y,_,p,q,e,b⟩
    have o := a.cost_spectrum p q b
    rwa [e,Nat.cast_add,add_comm,add_sub_cancel_right] at o

end
end Twin.Gap
