import Twin.RelayProof

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def code {n : ℕ} (l : Lit n) := (pair l).val

def Table (R : D → Env) {n : D → ℕ} (G : ∀ x,Source (n x)) :=
  ∀ j,Flat R (fun x => (G x).map (fun c => code (c j)))

def Literal (R : D → Env) {n : D → ℕ} (l : ∀ x,Lit (n x)) :=
  Easy R (fun x => code (l x))

def Entry (R : D → Env) {n : D → ℕ} (c : ∀ x,Row3 (n x)) :=
  ∀ j,Literal R (fun x => c x j)

theorem triple {a b c : ∀ x,Lit (n x)} (x : Literal R a) (y : Literal R b)
    (z : Literal R c) : Entry R (fun t => row (a t) (b t) (c t)) := by
  intro j
  by_cases i : j=0
  · subst j;exact x
  by_cases k : j=1
  · subst j;exact y
  simpa only [row,if_neg i,if_neg k] using z

theorem encode {a : ∀ x,Fin (n x)} {b : D → Bool}
    (x : Easy R (fun i => (a i).val)) (y : Fast R (fun i => b i=true)) :
    Literal R (fun i => (a i,b i)) :=
  ((num _ 2).mul x).add (y.ite (num _ 0) (num _ 1))

theorem typed {a : ∀ x,Fin (n x)} (x : Easy R (fun i => (a i).val)) (b : Bool) :
    Literal R (fun i => (a i,b)) := encode x (Poly.test _ _)

variable {F G : ∀ x,Source (n x)}

theorem Table.app (a : Table R F) (b : Table R G) :
    Table R (fun x => F x++G x) := by
  intro j
  simp only [List.map_append]
  exact (a j).app (b j)

theorem Table.len (a : Table R F) : Easy R (fun x => (F x).length) :=
  (a 0).len.congr fun _ => List.length_map _

theorem Table.atIndex (a : Table R F) (y : View R S p) (i : ∀ x,Fin (F (p x)).length)
    (k : Easy S (fun x => (i x).val)) :
    Entry S (fun x => (F (p x)).get (i x)) := by
  intro j
  apply ((a j).get y k).congr
  intro x
  simp [cell,List.getD_eq_getElem?_getD,(i x).isLt]

theorem tabulate (b : Easy R m)
    {f : ∀ x,Fin (m x) → Row3 (n x)}
    (g : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x,Fin (m (q x)),Easy V (fun x => (i x).val) →
        Entry V (fun x => f (q x) (i x))) :
    Table R (fun x => List.ofFn (f x)) := by
  intro j
  simp only [List.map_ofFn]
  apply flat_of b
  exact fun {_ _ _} v i e => g v i e j

theorem box {w : D → ℕ} (b : Easy R m) (d : Easy R w)
    {f : ∀ x,Fin (m x) → Fin (w x) → Row3 (n x)}
    (g : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x,Fin (m (q x)), ∀ j : ∀ x, Fin (w (q x)),
      Easy V (fun x => (i x).val) → Easy V (fun x => (j x).val) →
        Entry V (fun x => f (q x) (i x) (j x))) :
    Table R (fun x => rectangle (f x)) := by
  apply tabulate (b.mul d)
  exact fun {_ _ _} v i e => g v (fun x => (i x).divNat) (fun x => (i x).modNat)
    (e.div (v d)) (e.mod (v d))

end
end Twin.Relay
