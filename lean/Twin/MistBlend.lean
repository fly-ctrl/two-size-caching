import Twin.MistClean

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Blend
open Capsule.Mix
variable {n : ℕ} (s : Spec) (M : Finset (Fin n)) (t : ℕ)
variable (a : Vector (Mix.first s M t).net) (b : Vector (Mix.last s M t).net)
    (d : ℝ)

def pair : Vector (net s M t) :=
  Sum.elim (Sum.elim a b) (fun _ => d)

theorem lift (x : Vector (net s M t)) :
    pair s M t (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr) (x (.inr ())) = x := by
  funext i
  rcases i with (i|i)|i <;> rfl

theorem incoming_pair (u r : ℕ) :
    incoming (net s M t) (pair s M t a b d) u r =
    incoming (Mix.first s M t).net a u r+incoming (Mix.last s M t).net b u r+
      if t=u ∧ n<r then d else 0 := by
  rw [stack_in,stack_in]
  congr 1
  change (∑ _i : Unit, if t=u ∧ n+1≤r then d else 0)=_
  simp [Nat.succ_le_iff]

theorem outgoing_pair (u r : ℕ) :
    outgoing (net s M t) (pair s M t a b d) u r =
    outgoing (Mix.first s M t).net a u r+outgoing (Mix.last s M t).net b u r+
      if t+s.x=u then d else 0 := by
  rw [stack_out,stack_out]
  congr 1
  change (∑ _i : Unit, if t+s.x=u ∧ 0≤r then d else 0)=_
  simp

theorem across_pair (u : ℕ) :
    (net s M t).across (pair s M t a b d) u =
    (Mix.first s M t).net.across a u+(Mix.last s M t).net.across b u+
      if t≤u ∧ u<t+s.x then d else 0 := by
  rw [stack,stack]
  congr 1
  change (∑ _i : Unit, if t≤u ∧ u<t+s.x then d else 0)=_
  simp

theorem entry (r) :
    incoming (net s M t) (pair s M t a b d) t r =
      measure (Mix.first s M t) a r+(if n<r then d else 0) := by
  have ne : ∀ v, mid s M t v≠t := fun v => (interior s M t v).1.ne'
  rw [incoming_pair,starts,starts]
  simp [Mix.first,Mix.last,ne,measure,Nat.succ_le_iff]

theorem exit (r) :
    outgoing (net s M t) (pair s M t a b d) (finish s t) r =
      measure (Mix.last s M t) b r := by
  have ne : ∀ v, mid s M t v≠finish s t := fun v => (interior s M t v).2.ne
  have e : t+s.x ≠ finish s t := (Nat.lt_add_of_pos_right s.hy).ne
  rw [outgoing_pair,stops,stops]
  simp [Mix.first,Mix.last,ne,e,measure,Nat.succ_le_iff]

end Blend

end
end Twin.Mist

