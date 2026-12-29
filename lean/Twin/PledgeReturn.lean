import Twin.PledgeBundle

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

variable {L : ∀ x,Finset (Fin (n x))} {W V : ∀ x,Row (n x)} {i : ∀ x,Fin (n x)}
theorem begin_roll (b : Easy R n) (m : Marked R L) (v : Values R W) (u : Values R V) (k : Easy R t) :
    Roll R (fun x => recorded (Mix.first s (L x) (t x)) (W x) (V x)) := by
  apply tables b _ v u
  · intro T H q a i h
    have u := m a i h
    exact ⟨a k,h.succ,u.ite ((a k).add (num _ _)) ((a k).add (num _ _)),h.succ,
      u.ite (num _ _) (num _ _)⟩
  intro T H q a i h
  exact (m a i h).ite (num _ _) (num _ _)

theorem end_roll (b : Easy R n) (m : Marked R L) (v : Values R W) (u : Values R V) (k : Easy R t) :
    Roll R (fun x => recorded (Mix.last s (L x) (t x)) (W x) (V x)) := by
  apply tables b _ v u
  · intro T H q a i h
    have u := m a i h
    exact ⟨u.ite ((a k).add (num _ _)) ((a k).add (num _ _)),h.succ,
      ((a k).add (num _ _)).add (num _ _),h.succ,u.ite (num _ _) (num _ _)⟩
  intro T H q a i h
  exact (m a i h).ite (num _ _) (num _ _)


def comeback (s : Spec) (k t r : ℕ) : Sheet :=
  ⟨⟨Mix.back s k t,fun _ => true⟩,fun _ => token true r⟩

theorem amount_back (s : Spec) (k t r : ℕ) (f : Price) :
    (comeback s k t r).total f=f 0 ⟨t,k+1,t+s.x,0,s.a⟩ true (2*r+1) := by
  change (∑ _ : Unit,f 0 ⟨t,k+1,t+s.x,0,s.a⟩ true (2*r+1))=_
  simp

theorem returns (s : Spec) (b : Easy R n) (k : Easy R t) (u : Values R V)
    (e : Easy R (fun x => (i x).val)) :
    Roll R (fun x => comeback s (n x) (t x) (Mix.slot s (V x) (i x))) := by
  have m := (u.pre b (View.id R) e.succ).sub (num _ s.a)
  intro T H q a f g
  simp only [amount_back]
  exact g (View.id H) (num _ _) ⟨a k,(a b).succ,(a k).add (num _ _),num _ 0,num _ _⟩
    (Poly.test _ _) (a (((num _ 2).mul m).add (num _ 1)))

end
end Twin.Pledge

