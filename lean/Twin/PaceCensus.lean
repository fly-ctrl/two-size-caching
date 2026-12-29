import Twin.PaceCharge
import Twin.PacePlace

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

variable (A)
def radix := A.n+A.c+A.total+1

def localCheck (t i : ℕ) (a : Card) :=
  A.legal ∧ A.occupied t i a.name ∧
  (i=0 → a.used=A.base t) ∧
  (i=0 → t=0 → a.total=0) ∧
  (i=A.c → a.used≤A.c) ∧
  (i=0 → t=A.T → A.goal≤a.total)

def side (t i : ℕ) (a : Card) (j : ℕ) (b : Card) :=
  (a.name<A.n → a.name≠b.name) ∧
  (i+1=j → b.used=a.used+A.extraLoad t a.name ∧ b.total=a.total+A.earn t a.name)

def next (t i : ℕ) (a : Card) (j : ℕ) (b : Card) :=
  (i=j → A.follows t a.name b.name) ∧
    (i=A.c → j=0 → b.total=a.total)

abbrev Table := ℕ → ℕ → Card

structure Rules (a : Table) : Prop where
  single : ∀ t, t≤A.T+1 → ∀ i, i≤A.c → A.localCheck t i (a t i)
  two : ∀ t, t≤A.T+1 → ∀ i, i≤A.c → ∀ j, j≤A.c → i≠j → A.side t i (a t i) j (a t j)
  move : ∀ t, t<A.T+1 → ∀ i, i≤A.c → ∀ j, j≤A.c → A.next t i (a t i) j (a (t+1) j)

def system : Scheme where
  lanes := A.c+1
  labels := A.radix*(A.radix*A.radix)
  steps := A.T+1
  localTest t i z := A.localCheck t i (Card.parse A.radix z)
  across t i z j y := A.side t i (Card.parse A.radix z) j (Card.parse A.radix y)
  step t i z j y := A.next t i (Card.parse A.radix z) j (Card.parse A.radix y)

theorem unpack (e : A.system.yes) : ∃ a, A.Rules a := by
  obtain ⟨z,h,u,v⟩ := e
  let a : Table := fun t i => if p : i<A.c+1
    then Card.parse A.radix (z t ⟨i,p⟩) else ⟨0,0,0⟩
  have get (t i : ℕ) (p : i≤A.c) :
      a t i=Card.parse A.radix (z t ⟨i,Nat.lt_succ_of_le p⟩) := dif_pos (Nat.lt_succ_of_le p)
  refine ⟨a,?_,?_,?_⟩
  · intro t ht i hi
    rw [get _ _ hi]
    exact (h _ ht _).2
  · intro t ht i hi j hj d
    rw [get _ _ hi,get _ _ hj]
    exact u _ ht _ _ (fun x => d (congrArg Fin.val x))
  intro t ht i hi j hj
  rw [get _ _ hi,get _ _ hj]
  exact v _ ht ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩

theorem encode {a : Table} (e : A.Rules a)
    (b : ∀ t, t≤A.T+1 → ∀ i, i≤A.c →
      (a t i).name<A.radix ∧ (a t i).used<A.radix ∧ (a t i).total<A.radix) :
    A.system.yes := by
  let z : A.system.Form := fun t i => Card.pack A.radix (a t i.val)
  have get (t : ℕ) (h : t≤A.system.steps) (i : Fin A.system.lanes) :
      Card.parse A.radix (z t i)=a t i.val :=
    Card.exactness (b t h _ (Nat.le_of_lt_succ i.isLt)).1
      (b t h _ (Nat.le_of_lt_succ i.isLt)).2.1
  refine ⟨z,?_,?_,?_⟩
  · intro t ht i
    have k := Nat.le_of_lt_succ (show i.val<A.c+1 from i.isLt)
    obtain ⟨x,y,w⟩ := b t ht _ k
    refine ⟨Card.small x y w,?_⟩
    change A.localCheck _ _ (Card.parse _ _)
    rw [get _ ht]
    exact e.single _ ht _ k
  · intro t ht i j hij
    change A.side _ _ (Card.parse _ _) _ (Card.parse _ _)
    rw [get _ ht,get _ ht]
    exact e.two _ ht _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)
      (fun x => hij (Fin.ext x))
  intro t ht i j
  change A.next _ _ (Card.parse _ _) _ (Card.parse _ _)
  rw [get _ ht.le,get _ ht]
  exact e.move _ ht _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)

end Slab

end
end Twin.Pace
