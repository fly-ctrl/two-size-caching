import Twin.PolyTally

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {n : D → ℕ}
def Values (R : D → Env) {n : D → ℕ} (v : ∀ x, Fin (n x) → ℕ) : Prop :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
      Easy V (fun x => v (q x) (i x))

theorem Values.pre {v : ∀ x, Fin (n x) → ℕ} (a : Values R v) (b : Easy R n)
    {p : D' → D} (h : View R S p) {r : D' → ℕ} (d : Easy S r) :
    Easy S (fun x => Row.pre (v (p x)) (r x)) := by
  unfold Row.pre
  apply (h b).collect
  intro T V q w i k
  exact (k.lt (w d)).ite (a (h.thenView w) i k) (num _ 0)

theorem bundle (B : ∀ x, Bundle (n x)) (b : Easy R n)
    (m : Values R (n:=n) (fun x => (B x).num))
    (j : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fields V (fun x => (B (q x)).task (i x))) :
    Reads R (fun x => (B x).net) := by
  intro T V p h f c
  simp only [tally_bundle]
  apply (h b).collect
  intro T' V' p' h' i k
  have w := h.thenView h'
  apply (m w i k).collect
  intro T'' V'' p'' h'' l a
  exact c (h'.thenView h'') ((h'' (m.pre b w k)).add a) ((j w i k).pull h'')

def Mask (R : D → Env) {n : D → ℕ} (M : ∀ x, Finset (Fin (n x))) : Prop :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
      Fast V (fun x => i x ∈ M (q x))

variable (s : Spec) {M : ∀ x, Finset (Fin (n x))} {t : D → ℕ}

theorem checkpoint (b : Easy R n) (d : Easy R t) :
    Reads R (fun x => (check s (n x) (t x)).net) := by
  apply bundle _ b
  · intro T V q h i k
    exact num _ s.h
  intro T V q h i k
  exact ⟨h d,k.succ,(h d).add (num V s.y),k.succ,num V s.b⟩

theorem first (b : Easy R n) (d : Easy R t) (a : Mask R M) :
    Reads R (fun x => (Gate.first s (M x) (t x)).net) := by
  apply bundle _ b
  · intro T V q h i k
    exact (a h i k).ite (num V (s.m-1)) (num V s.h)
  intro T V q h i k
  exact ⟨h d,k.succ,(a h i k).ite ((h d).add (num V s.x)) ((h d).add (num V s.y)),
    k.succ,(a h i k).ite (num V s.a) (num V s.b)⟩

theorem last (b : Easy R n) (d : Easy R t) (a : Mask R M) :
    Reads R (fun x => (Gate.last s (M x) (t x)).net) := by
  apply bundle _ b
  · intro T V q h i k
    exact (a h i k).ite (num V s.h) (num V s.m)
  intro T V q h i k
  exact ⟨(a h i k).ite ((h d).add (num V s.x)) ((h d).add (num V s.y)),k.succ,
    ((h d).add (num V s.x)).add (num V s.y),k.succ,(a h i k).ite (num V s.b) (num V s.a)⟩

theorem tally_back (n t : ℕ) (f : Pay) :
    tally (Gate.back s n t) f=f 0 ⟨t,n+1,t+s.x,0,s.a⟩ := by
  change (∑ _ : Unit, f 0 ⟨t,n+1,t+s.x,0,s.a⟩)=_
  simp

theorem back (b : Easy R n) (d : Easy R t) :
    Reads R (fun x => Gate.back s (n x) (t x)) := by
  intro T V q h f c
  simp only [tally_back]
  exact c (View.id V) (num _ 0)
    (j:=fun x => ⟨t (q x),n (q x)+1,t (q x)+s.x,0,s.a⟩)
    ⟨h d,(h b).succ,(h d).add (num V s.x),num _ 0,num _ s.a⟩

def part {n : ℕ} (M : Finset (Fin n)) (t : ℕ) :=
  (check s n t).net.plus (Gate.net s M (t+s.y))

theorem segment (b : Easy R n) (d : Easy R t) (a : Mask R M) :
    Reads R (fun x => part s (M x) (t x)) := by
  have g := d.add (num R s.y)
  exact (checkpoint s b d).plus (((first s b g a).plus (last s b g a)).plus (back s b g))

end
end Twin.Poly
