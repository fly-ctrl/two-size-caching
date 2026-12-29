import Twin.CapsuleHandoff
import Twin.CapsuleAccept

namespace Twin.Capsule
open Finset Row

variable {v : ℕ} (s : Spec) (σ : Bool)

def test (z : Bool) (e : Triple v) (j : Fin 3) :=
  (rinse s (Cols v) z).seq ((Mix.block s {side (e j) σ,tag v j}).seq
    (plain s (Cols v) false false))

def clause (e : Triple v) :=
  (test s σ true e 0).seq ((test s σ false e 1).seq (test s σ false e 2))

def line : List (Triple v) → Block s (Cols v) → Block s (Cols v)
  | [],B => B
  | e::es,B => (clause s σ e).seq (line es B)

def tail (v : ℕ) :=
  (plain s (Cols v) true false).seq (Plain.slab s false false (final v))

def head (v : ℕ) := Plain.slab s false false (first v)

def circuit (F : Formula v) :=
  (head s v).seq (line s false F.neg (line s true F.pos (tail s v)))

def descent (V U : Panel v) := ∀ r,r≤2*v → pre U r≤pre V r

variable {s σ} {V U W : Panel v}

theorem descent.refl (V : Panel v) : descent V V := fun _ _ => le_rfl

theorem descent.trans (a : descent V W) (b : descent W U) : descent V U :=
  fun r h => (b r h).trans (a r h)

theorem descent.fix (a : descent V W) (b : descent W U) (i : fixed s V)
    (j : fixed s U) : fixed s W := by
  intro k e
  exact le_antisymm ((a _ (by omega : 2*k≤2*v)).trans_eq (i k e))
    ((j k e).symm.trans_le (b _ (by omega)))

theorem below_descend (h : below V U) : descent V U := fun i _ => h i

abbrev Filled (s : Spec) (V : Panel v) := full s (capacity s v) V

structure Test (s : Spec) (z : Bool) (i j : Fin (Cols v)) (V M U : Panel v) : Prop where
  left : Filled s V
  rinse : (Capsule.rinse s (Cols v) z).Run (capacity s v) V M
  gate : Mix.Step s {i,j} M U
  right : Filled s U

theorem test_read {z : Bool} {e : Triple v} {j : Fin 3} (h : Filled s V)
    (g : (test s σ z e j).Run (capacity s v) V U) :
    ∃ M, Test s z (side (e j) σ) (tag v j) V M U := by
  obtain ⟨M,r,t⟩ := g.split
  obtain ⟨P,l,m⟩ := t.split
  obtain ⟨d,f⟩ := Plain.read m
  have a : Filled s M := (wash_read r).1
  have b : Filled s U := d
  exact ⟨M,h,r,Mix.derive l (fun i => f i (.inl rfl)) a.dvd b.dvd,b⟩

end Twin.Capsule

