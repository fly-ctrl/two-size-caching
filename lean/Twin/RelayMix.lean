import Twin.RelayBundle

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {s : Spec} {t : D → ℕ} {L : ∀ x,Finset (Fin (n x))}
    {W : ∀ x,Row (n x)}

def Marked (R : D → Env) {n : D → ℕ} (L : ∀ x,Finset (Fin (n x))) :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fast V (fun x => i x ∈ L (q x))

theorem start (b : Easy R n) (m : Marked R L) (v : Values R W) (k : Easy R t) :
    Roll R (fun x => group (Mix.first s (L x) (t x)) (W x)) := by
  apply put b _ v
  · intro T H q a i h
    have u := m a i h
    exact ⟨a k,h.succ,u.ite ((a k).add (num _ _)) ((a k).add (num _ _)),h.succ,
      u.ite (num _ _) (num _ _)⟩
  intro T H q a i h
  exact (m a i h).ite (num _ _) (num _ _)

theorem land (b : Easy R n) (m : Marked R L) (v : Values R W) (k : Easy R t) :
    Roll R (fun x => group (Mix.last s (L x) (t x)) (W x)) := by
  apply put b _ v
  · intro T H q a i h
    have u := m a i h
    exact ⟨u.ite ((a k).add (num _ _)) ((a k).add (num _ _)),h.succ,
      ((a k).add (num _ _)).add (num _ _),h.succ,u.ite (num _ _) (num _ _)⟩
  intro T H q a i h
  exact (m a i h).ite (num _ _) (num _ _)

def back (s : Spec) (n t : ℕ) : Sheet := ⟨⟨Mix.back s n t,fun _ => true⟩,fun _ => s.a⟩

theorem back_sum (s : Spec) (n t : ℕ) (f : Price) :
    (back s n t).total f=f 0 ⟨t,n+1,t+s.x,0,s.a⟩ true s.a := by
  change (∑ _ : Unit,f 0 ⟨t,n+1,t+s.x,0,s.a⟩ true s.a)=_
  simp

theorem returns (s : Spec) (b : Easy R n) (k : Easy R t) :
    Roll R (fun x => back s (n x) (t x)) := by
  intro T H q a f g
  simp only [back_sum]
  exact g (View.id H) (num _ _) ⟨a k,(a b).succ,(a k).add (num _ _),num _ 0,num _ _⟩
    (Poly.test _ _) (num _ _)

theorem mix (s : Spec) {L : ∀ x,Finset (Fin (n x+3))} {U V : ∀ x,Row (n x+3)}
    (b : Easy R n) (m : Marked R L) (u : Values R U) (v : Values R V) (k : Easy R t) :
    Roll R (fun x => ⟨Mix.board s (L x) (t x),Mist.Blend.load s (L x) (V x) (U x) (t x)⟩) :=
  ((start (s:=s) (b.add (num _ 3)) m u k).join
    (land (s:=s) (b.add (num _ 3)) m v k)).join (returns s (b.add (num _ 3)) k)

end
end Twin.Relay

