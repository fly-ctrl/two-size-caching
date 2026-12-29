import Twin.TallyCan

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

structure Money (a : Sheet) (s : Spec) (C W : ℕ) : Prop where
  cert : Cert a.line s C a.price a.units
  lattice : Gap.unitFee s ∣ W
  room : 2*(s.ca*s.cb)≤W
  no : ∀ p,a.line.Fits p C → priceSet s W (a.line.value s p)
  yes : ∀ z,priceSet s W z → holds a.line s C z

theorem last_money (h : Stock a s C r) (c : s.b≤C) (f : s.ca*s.cb≤r)
    (t : Tail s a.price X Y) : Money (a.last s X Y) s C ((a.last s X Y).whole s r) := by
  refine ⟨h.cert.combine (suffix_cert c X Y),?_,?_,last_bound h c,fun _ => last_works h c f t⟩
  · rw [last_top h]
    exact dvd_add (Nat.dvd_sub (feeMultiple h.fee)
      (dvd_mul_of_dvd_left (Gap.multiple (Gap.minimum s).2) r)) (feeMultiple ⟨X,Y,rfl⟩)
  rw [last_top h]
  have := t.2
  have := Nat.mul_le_mul_left s.cb t.1
  unfold amount
  rw [mul_comm s.ca s.cb]
  omega

namespace Money
variable (e : Money a s C W)
include e

theorem amounts (z) : (found a.line s C z ↔ priceSet s W z) ∧
    (stable a.line s C z ↔ priceSet s W z) ∧ (holds a.line s C z ↔ priceSet s W z) := by
  have h (m : found a.line s C z) : priceSet s W z := by
    obtain ⟨p,v,rfl⟩ := m
    exact e.no p v
  have g (m : stable a.line s C z) : found a.line s C z := by
    obtain ⟨p,_,v,_,k⟩ := m
    exact ⟨_,v,k⟩
  have u (b : holds a.line s C z) := (occupied e.cert.word b).1
  exact ⟨⟨h,g ∘ u ∘ e.yes z⟩,⟨h ∘ g,u ∘ e.yes z⟩,⟨h ∘ g ∘ u,e.yes z⟩⟩

theorem execution (h : priceSet s W z) :
    z≤2*a.line.allFees s ∧
    Seam.Outcome.realizes e.cert.word C (a.line.budget s z) := by
  obtain ⟨⟨p,_,b,_,q⟩,v⟩ := occupied e.cert.word (e.yes _ h)
  have l := e.cert.word.bill
    (e.cert.word.inject ((e.cert.word.optional_iff p).mpr b))
  rw [e.cert.word.hits_retain,q] at l
  exact ⟨by omega,v⟩

end Money

end
end Twin.Tally
