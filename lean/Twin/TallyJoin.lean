import Twin.TallyBundle

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

theorem total (u : Stock a s C r) (v : Stock b s C q) :
    Gap.least s*(r+q)≤(a.join b).price :=
  (mul_add ..).le.trans (Nat.add_le_add u.budget v.budget)

theorem append_top (u : Stock a s C r) (v : Stock b s C q) :
    (a.join b).whole s (r+q)=a.whole s r+b.whole s q := by
  change a.price+b.price-Gap.least s*(r+q)=_
  rw [mul_add]
  have := agreement u
  have := agreement v
  omega

theorem append_bound (u : Stock a s C r) (v : Stock b s C q)
    (p : (a.join b).Id → Bool) (h : (a.join b).line.Fits p C) :
    (a.join b).line.value s p≤(a.join b).whole s (r+q) ∧
      Blow s ((a.join b).whole s (r+q)-(a.join b).line.value s p) := by
  change a.Id⊕b.Id → Bool at p
  have f := seq_fit u.cert.word v.cert.word h
  obtain ⟨g,k⟩ := u.no _ f.1
  obtain ⟨i,j⟩ := v.no _ f.2
  rw [append_top u v]
  change (seq a.line b.line).value s p≤_ ∧ Blow s (_-(seq a.line b.line).value s p)
  rw [compound]
  refine ⟨Nat.add_le_add g i,?_⟩
  have eq : a.whole s r-a.line.value s (p ∘ Sum.inl)+
    (b.whole s q-b.line.value s (p ∘ Sum.inr))=
    a.whole s r+b.whole s q-(a.line.value s (p ∘ Sum.inl)+b.line.value s (p ∘ Sum.inr)) := by omega
  rw [← eq]
  exact k.add j

def reserve (a : Sheet) (s : Spec) (C r d : ℕ) :=
  ∃ u,u+d=a.whole s r ∧ holds a.line s C u

theorem append_at (u : Stock a s C r) (v : Stock b s C q)
    (g : reserve a s C r i) (j' : reserve b s C q j) :
    reserve (a.join b) s C (r+q) (i+j) := by
  obtain ⟨x,h,p⟩ := g
  obtain ⟨y,e,k⟩ := j'
  exact ⟨x+y,by rw [append_top u v];omega,seq_place u.cert.word v.cert.word p k⟩

theorem link (u : Stock a s C r) (v : Stock b s C q)
    (g : ∀ i,i≤r+q → i<s.ca*s.cb → Blow s i → reserve (a.join b) s C (r+q) i) :
    Stock (a.join b) s C (r+q) :=
  ⟨u.cert.combine v.cert,add_sum u.fee v.fee,total u v,append_bound u v,g⟩

end
end Twin.Tally
