import Twin.DirectCount
import Twin.Graph

namespace Twin.Direct
open Finset

namespace Layout
open Clock
variable {n : ℕ} (G : Graph n) (k : ℕ)

abbrev Arc := ↥G.edges
abbrev Id := (Fin n × Slot k) ⊕ (Arc G × Bool)
def x (e : Arc G) := e.val.1
def y (e : Arc G) := e.val.2

theorem edge (e : Arc G) : x G e < y G e ∧ G (x G e) (y G e)=true :=
  (mem_filter.mp e.property).2

def slotCode (j : Fin n × Slot k) := j.1.val*(k+2)+j.2.val

theorem faithful : Function.Injective (slotCode (n:=n) k) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ g
  change i.val*(k+2)+u.val=j.val*(k+2)+v.val at g
  rcases lt_trichotomy i j with h|rfl|h
  · exact (Rank.radix (b:=v.val) h u.isLt).ne g |>.elim
  · exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel g))
  exact (Rank.radix (b:=u.val) h v.isLt).ne g.symm |>.elim

def indices : Number (Id G k) :=
  (enumBy _ (faithful (n:=n) k)).sum
    (enumBy (fun e : Arc G => Rank.pair e.val)
      (fun _ _ h => Subtype.ext (Rank.pair_inj h))).events

def key : Id G k × Bool → ℕ
  | (.inl (i,j),false) => mark k i.val (openAt j)
  | (.inl (i,j),true) => mark k i.val (closeAt j)
  | (.inr (e,_),false) => mark k (x G e).val (hole k false)
  | (.inr (e,b),true) => mark k (y G e).val (hole k b)

def trace : Trace (Id G k) where
  stamp := key G k
  number := indices G k
  positive := by
    rintro (⟨i,j⟩|⟨e,b⟩)
    · exact Nat.add_lt_add_left (Clock.length j) _
    exact less (edge G e).1 (gap_lt k false)

def panel (i : Fin n) : Panel (trace G k) k i.val :=
  ⟨fun j => .inl (i,j),fun _ => rfl,fun _ => rfl⟩

theorem cards : Fintype.card (Id G k)=n*(k+2)+2*G.edges.card := by
  simp [Id,Arc,Slot,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

end Layout

end Twin.Direct
