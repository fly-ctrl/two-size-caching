import Twin.TallyEnd

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

theorem maximum (h : Stock a s C r) : holds a.line s C (a.whole s r) := by
  obtain ⟨u,q,v⟩ := h.yes 0 (Nat.zero_le r) (Nat.mul_pos s.hca s.hcb) .zero
  rw [Nat.add_zero] at q
  exact q ▸ v

theorem last_works (h : Stock a s C r) (c : s.b≤C) (f : s.ca*s.cb≤r)
    (t : Tail s a.price X Y) (g : priceSet s ((a.last s X Y).whole s r) z) :
    holds (a.last s X Y).line s C z := by
  rw [last_top h] at g
  obtain ⟨l,b,d⟩ := g
  have u := (finish_cert s X Y c).word
  by_cases m : z≤s.ca*X
  · have e := seq_place h.cert.word u (bypass h.cert.word c) (tail_small c t.1 b m)
    rw [zero_add] at e
    exact e
  let j := a.whole s r+amount s X Y-z
  have p : j≤s.ca*X := by
    have := t.2
    have := agreement h
    unfold j amount
    omega
  by_cases w : j<s.ca*s.cb
  · obtain ⟨v,o,act⟩ := h.yes j (w.le.trans f) w d
    have e := seq_place h.cert.word u act (finish_whole c)
    rw [show v+amount s X Y=z by unfold j at o;omega] at e
    exact e
  obtain ⟨v,o,act⟩ := suffix_room c t.1 (fullFee d.lattice (not_lt.mp w)) p
  have e := seq_place h.cert.word u (maximum h) act
  rw [show a.whole s r+v=z by omega] at e
  exact e

end
end Twin.Tally
