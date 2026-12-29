import Twin.PolyReduction

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

theorem every {I : Type} [Fintype I] {P : D → I → Prop}
    (h : ∀ i, Fast R (fun x => P x i)) : Fast R (fun x => ∀ i, P x i) := by
  classical
  have l (s : Finset I) : Fast R (fun x => ∀ i ∈ s, P x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using test R True
    | @insert i s b ih =>
      exact ((h i).and ih).congr fun _ => by simp
  simpa using l univ

theorem someOf {I : Type} [Fintype I] {P : D → I → Prop}
    (h : ∀ i, Fast R (fun x => P x i)) : Fast R (fun x => ∃ i, P x i) :=
  (every (P:=fun x i => ¬P x i) fun i => (h i).not).not.congr fun x => by simp

structure Check (D : Type) (r : ℕ) where
  rows : D → ℕ
  bound : D → ℕ
  addr : D → ℕ → Fin r → ℕ
  ok : D → ℕ → (Fin r → ℕ) → Prop

variable {r : ℕ}

structure Uniform (R : D → Env) (L : Check D r) : Prop where
  rows : Easy R L.rows
  bound : Easy R L.bound
  addr : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t : T → ℕ⦄, Easy V t → ∀ j, Easy V (fun x => L.addr (p x) (t x) j)
  ok : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t : T → ℕ⦄, Easy V t → ∀ ⦃a : T → Fin r → ℕ⦄, (∀ j, Easy V (fun x => a x j)) →
      Fast V (fun x => L.ok (p x) (t x) (a x))

def Check.good (L : Check D r) (x : D) (w : ℕ → ℕ) :=
  (∀ i, w i≤L.bound x) ∧
    ∀ t : Fin (L.rows x), L.ok x t.val (fun j => w (L.addr x t.val j))
def Check.accept (L : Check D r) (x : D) := ∃ w, L.good x w

def LocalNP (A : Language) := ∃ (r : ℕ) (L : Check Data r),
    Uniform tape L ∧ ∀ x, A x ↔ L.accept x

def Complete (B : Language) := LocalNP B ∧ ∀ A, LocalNP A → ManyOne A B

end
end Twin.Poly

