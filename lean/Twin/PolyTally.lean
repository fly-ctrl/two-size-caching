import Twin.PolyTest

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

abbrev Pay := ℕ → Job → ℕ

def tally (N : Net) (f : Pay) := ∑ i, f (N.num.code i) (N.job i)

def shift (f : Pay) (b : ℕ) : Pay := fun i => f (b+i)

theorem shift_zero (f : Pay) : shift f 0=f := by funext i j; simp [shift]
theorem shift_add (f : Pay) (a b : ℕ) : shift (shift f a) b=shift f (a+b) := by
  funext i j
  simp only [shift,Nat.add_assoc]

theorem tally_plus (N M : Net) (f : Pay) :
    tally (N.plus M) f=tally N f + tally M (shift f N.count) := by
  change (∑ i : N.Id ⊕ M.Id, f ((N.num.sum M.num).code i)
    (Sum.elim N.job M.job i)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem tally_size (N : Net) : tally N (fun _ _ => 1) = N.count := by
  change _ = Fintype.card N.Id
  simp [tally]

theorem tally_bundle {n : ℕ} (B : Bundle n) (f : Pay) : tally B.net f=
    ∑ i, ∑ j : Fin (B.num i), f (Row.pre B.num i.val+j.val) (B.task i) := by
  change (∑ i : Σ v : Fin n, Fin (B.num v), f (B.numbers.code i) (B.task i.1)) = _
  rw [Fintype.sum_sigma]
  rfl

structure Fields (R : D → Env) (k : D → Job) : Prop where
  l : Easy R (fun x => (k x).l)
  i : Easy R (fun x => (k x).i)
  r : Easy R (fun x => (k x).r)
  j : Easy R (fun x => (k x).j)
  d : Easy R (fun x => (k x).d)

theorem Fields.pull {j : D → Job} {p : D' → D} (a : Fields R j) (h : View R S p) :
    Fields S (fun i => j (p i)) := ⟨h a.l,h a.i,h a.r,h a.j,h a.d⟩

def Cost (R : D → Env) (f : D → Pay) : Prop :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ ⦃i : T → ℕ⦄ ⦃j : T → Job⦄, Easy V i → Fields V j → Easy V (fun x => f (q x) (i x) (j x))

def Reads (R : D → Env) (N : D → Net) : Prop :=
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
    ∀ ⦃f : T → Pay⦄, Cost V f → Easy V (fun x => tally (N (q x)) (f x))

variable {f : D → Pay} {N M : D → Net} {p : D' → D}
theorem Cost.pull (a : Cost R f) (h : View R S p) :
    Cost S (fun i => f (p i)) := fun {_ _ _} w {_ _} e l => a (h.thenView w) e l
theorem Reads.pull (a : Reads R N) (h : View R S p) :
    Reads S (fun i => N (p i)) := fun {_ _ _} w {_} e => a (h.thenView w) e
theorem Cost.shifted (a : Cost R f) {b : D → ℕ} (g : Easy R b) :
    Cost R (fun x => shift (f x) (b x)) :=
  fun {_ _ _} w {_ _} e h => a w ((w g).add e) h
theorem Reads.sum (a : Reads R N) (g : Cost R f) : Easy R (fun x => tally (N x) (f x)) :=
  a (View.id R) g
theorem Reads.count (a : Reads R N) : Easy R (fun i => (N i).count) :=
  (a.sum (f:=fun _ _ _ => 1) (fun {_ _ _} _ {_ _} _ _ => num _ 1)).congr
    fun _ => tally_size _
theorem Reads.plus (a : Reads R N) (b : Reads R M) : Reads R (fun i => (N i).plus (M i)) := by
  intro T V q h f c
  exact ((a h c).add (b h (c.shifted (h a.count)))).congr fun i => (tally_plus _ _ _).symm

end
end Twin.Poly
