import Twin.WrapperPlan

namespace Twin
open Line

def Wire.Bill (w : Wire) (s : Spec) (forced : Bool) (C B : ℕ) :=
  ∃ (b : w.Ok) (x : Inventory (Fin w.sizes.length)),
    (w.input b).Run forced C x ∧ (w.input b).cost s x = B

theorem Line.Word.exact_bill {I : Type} [Fintype I] {L : Line I} {s : Spec}
    {C Z d : ℕ} {forced : Bool} (a : L.Word s) (c : Number I)
    (p : I → Bool) (h : L.Possible forced p C) (g : L.value s p + d = Z) (le : 2*d ≤ Z) :
    (Wire.encode a.input c).Bill s forced C (L.budget s Z + d) := by
  have q := a.inject h
  have eq := a.bill q
  rw [a.hits_retain] at eq
  have lim : L.value s p ≤ L.allFees s := by
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  let b := Wire.encode_ok a.input c
  obtain ⟨y,z,w⟩ := (Wire.same a.input c b).preserve_bill s q
  exact ⟨b,y,z,w.trans (by unfold budget; omega)⟩

namespace Wrap
open Sequence Series
variable {n k : ℕ} (s : Spec) (F : ℕ → Graph n) (r : ℕ)

theorem allowance (hk : 2 ≤ k) :
    2*s.gap ≤ score s (stages F k) k (r+2) := by
  unfold score Spec.gap
  exact Nat.mul_le_mul hk ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))

theorem candidate (hn : 0 < n) (hk : 0 < k) :
    let L := route s (stages F k) k (r+2)
    ∃ p, L.Fits p (k*s.L) ∧ L.value s p + s.gap = score s (stages F k) k (r+2) := by
  obtain ⟨p,z,_⟩ := near s F r hn hk 0
  have q := valid s (stages F k) k (r+2)
  refine ⟨p,(q.split_fit _).mp z.fits,?_⟩
  apply Nat.eq_of_mul_eq_mul_left s.scale_pos
  rw [area]
  have e := z.credit
  rw [Nat.sub_zero] at e
  exact e

theorem candidate_bills (hn : 0 < n) (hk : 2 ≤ k) :
    let G := stages F k
    let A := output s G k (r+2)
    A.Bill s false (k*s.L) (cheap s G k (r+2) + s.gap) ∧
    (A.expand s).Bill s true (k*s.L+s.b) (full s G k (r+2) + s.gap) := by
  let G := stages F k
  let L := route s G k (r+2)
  have a := indices s G k (r+2)
  have w : output s G k (r+2) = Wire.encode a.input (network s G k (r+2)).num :=
    (valid s G k (r+2)).emit_eq
  obtain ⟨p,h,g⟩ := candidate s F r hn (by omega : 0 < k)
  have l := allowance s F r hk
  dsimp only
  rw [w,Wire.expand_eq _ a]
  constructor
  · exact a.exact_bill _ _ ((a.optional_iff p).mpr h) g l
  · let y : More (network s G k (r+2)).Id → Bool := Sum.elim p (fun _ => true)
    have fit := (a.forced_iff y).mpr h
    have eq : (L.pad s).value s y + s.gap = score s G k (r+2) +
        guardValue (network s G k (r+2)).Id s := by
      rw [pad_value]
      have yq : y ∘ Sum.inl = p := rfl
      have yt (t) : y (.inr t) = true := rfl
      simp only [yt, ↓reduceIte, yq,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul,guardValue]
      rw [add_right_comm,g]
    exact a.expanded.exact_bill _ y fit eq (l.trans (Nat.le_add_right _ _))

end Wrap
end Twin
