import Twin.RelayLayer

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


/-- In addition to name and actual interval, a callback can see
    the distinguished copy and exact LP occupancy. -/
abbrev Price := ℕ → Job → Bool → ℕ → ℕ

structure SheetFor (B : Type 1) (I : B → Type) where
  A : B
  load : I A → ℕ

abbrev Sheet := SheetFor Board (fun A => A.N.Id)

def Sheet.total (B : Sheet) (f : Price) :=
  ∑ i,f (B.A.N.num.code i) (B.A.N.job i) (B.A.lead i) (B.load i)

def Sheet.join (A B : Sheet) : Sheet := ⟨A.A.plus B.A,Sum.elim A.load B.load⟩

def later (f : Price) (d : ℕ) : Price := fun i => f (d+i)

theorem later_zero (f : Price) : later f 0=f := by funext i;simp [later]
theorem later_sum (f : Price) (a b : ℕ) : later (later f a) b=later f (a+b) := by
  funext i
  simp [later,Nat.add_assoc]

theorem Sheet.size (A : Sheet) : A.total (fun _ _ _ _ => 1)=A.A.N.count := by
  change (∑ _ : A.A.N.Id,(1:ℕ))=Fintype.card A.A.N.Id
  simp

theorem Sheet.total_join (A B : Sheet) (f : Price) :
    (A.join B).total f=A.total f+B.total (later f A.A.N.count) := by
  change (∑ i : A.A.N.Id ⊕ B.A.N.Id, f ((A.A.N.num.sum B.A.N.num).code i)
    (Sum.elim A.A.N.job B.A.N.job i) (Sum.elim A.A.lead B.A.lead i)
      (Sum.elim A.load B.load i)) = _
  rw [Fintype.sum_sum_type]
  rfl

def Rate (R : D → Env) (f : D → Price) : Prop :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ ⦃i : T → ℕ⦄ ⦃j : T → Job⦄ ⦃b : T → Bool⦄ ⦃z : T → ℕ⦄,
      Easy V i → Fields V j → Fast V (fun x => b x=true) → Easy V z →
      Easy V (fun x => f (q x) (i x) (j x) (b x) (z x))

def Roll (R : D → Env) (A : D → Sheet) :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ ⦃f : T → Price⦄,Rate V f → Easy V (fun x => (A (q x)).total (f x))

variable {f : D → Price} {A B : D → Sheet}

theorem Rate.pull (a : Rate R f) (h : View R S p) :
    Rate S (fun x => f (p x)) := fun {_ _ _} b {_ _ _ _} i j k w => a (h.thenView b) i j k w

theorem Rate.post (a : Rate R f) (h : Easy R n) :
    Rate R (fun x => later (f x) (n x)) :=
  fun {_ _ _} g {_ _ _ _} i j b z => a g ((g h).add i) j b z

theorem Roll.pull (a : Roll R A) (h : View R S p) :
    Roll S (fun x => A (p x)) := fun {_ _ _} u {_} k => a (h.thenView u) k

theorem Roll.on (a : Roll R A) (h : Rate R f) : Easy R (fun x => (A x).total (f x)) :=
  a (View.id R) h

theorem Roll.count (a : Roll R A) : Easy R (fun x => (A x).A.N.count) :=
  (a.on (f:=fun _ _ _ _ _ => 1)
    (fun {_ _ _} _ {_ _ _ _} _ _ _ _ => num _ 1)).congr fun _ => Sheet.size _

theorem Roll.join (a : Roll R A) (b : Roll R B) :
    Roll R (fun x => (A x).join (B x)) := by
  intro T V q h r k
  exact ((a h k).add (b h (k.post (h a.count)))).congr fun _ => (Sheet.total_join ..).symm

end
end Twin.Relay
