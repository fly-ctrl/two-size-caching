import Twin.TallySteps

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

def priceSet (s : Spec) (W z : ℕ) :=
  z≤W ∧ sumFee s z ∧ Blow s (W-z)

def suffix (s : Spec) (X Y : ℕ) : Sheet :=
  ⟨Fin X ⊕ Fin Y,inferInstance,finish s X Y,amount s X Y,
    Sum.elim (fullAmounts s.a X) (fullAmounts s.b Y)⟩

def Sheet.last (a : Sheet) (s : Spec) (X Y : ℕ) : Sheet :=
  a.join (suffix s X Y)

theorem suffix_cert (h : s.b≤C) (X Y) :
    Cert (suffix s X Y).line s C (suffix s X Y).price (suffix s X Y).units :=
  finish_cert s X Y h

theorem suffix_room (c : s.b≤C) (l : s.ca≤Y) (a : sumFee s d) (b : d≤s.ca*X) :
    ∃ u, u+d=amount s X Y ∧ holds (finish s X Y) s C u := by
  obtain ⟨i,j,v,w,e⟩ := smallSum a b l
  refine ⟨_,?_,choose_tail c (Nat.sub_le X i) (Nat.sub_le Y j)⟩
  have := Nat.mul_le_mul_left s.ca v
  have := Nat.mul_le_mul_left s.cb w
  simp only [amount,Nat.mul_sub]
  omega

theorem last_top (h : Stock a s C r) (X Y) :
    (a.last s X Y).whole s r=a.whole s r+amount s X Y := by
  change a.price+amount s X Y-Gap.least s*r=a.price-Gap.least s*r+_
  have := h.budget
  omega

theorem last_bound (h : Stock a s C r) (c : s.b≤C)
    (p : (a.last s X Y).Id → Bool) (f : (a.last s X Y).line.Fits p C) :
    priceSet s ((a.last s X Y).whole s r) ((a.last s X Y).line.value s p) := by
  change a.Id ⊕ (Fin X ⊕ Fin Y) → Bool at p
  have m := seq_fit h.cert.word (finish_cert s X Y c).word f
  obtain ⟨v,t⟩ := h.no _ m.1
  obtain ⟨g,w⟩ := finish_loses c _ m.2
  rw [last_top h]
  change priceSet s _ ((seq a.line (finish s X Y)).value s p)
  refine ⟨?_,value_sum ..,?_⟩
  · rw [compound]
    exact Nat.add_le_add v g
  rw [compound,show a.whole s r+amount s X Y-
      (a.line.value s (p ∘ Sum.inl)+(finish s X Y).value s (p ∘ Sum.inr))=
     a.whole s r-a.line.value s (p ∘ Sum.inl)+
       (amount s X Y-(finish s X Y).value s (p ∘ Sum.inr)) by omega]
  exact t.add (Blow.prior w)

end
end Twin.Tally

