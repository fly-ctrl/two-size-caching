import Twin.BinaryLanguage

namespace Twin.Binary
open Finset Poly
section

open Counter
variable {D D' : Type} {R : D → Env} {S : D' → Env}
variable {p : D → Data} {t : D → ℕ} {r : ℕ} {v : D → Fin r → ℕ}

theorem rawModel (a : Bits R p) : Model tape R p := by
  refine ⟨fun _ => Poly.num _ 0,?_⟩
  intro T V q h i e
  apply (e.zero.ite (h a.len) (a.get h (e.sub (Poly.num _ 1))).bit).congr
  intro x
  cases i x with
  | zero => rfl
  | succ i => rfl

def fake (u : D → Data) (x : D) := emptyGuess (u x)

theorem trial (a : Bits R p) (u : Easy R t)
    (g : ∀ j, Easy R (fun x => v x j)) : Model (probes (fake p) t v) R id := by
  refine ⟨?_,?_⟩
  · intro j
    cases j with
    | zero => exact u
    | succ j =>
      change Easy R (fun x => if b : j<r then v x ⟨_,b⟩ else 0)
      by_cases b : j<r
      · simp only [dif_pos b]; exact g _
      simp only [dif_neg b]
      exact Poly.num _ _
  intro T V q h i e
  exact (rawModel a).input h e

def transform (p : D → Data) (L : Check Data r) : Check D r where
  rows x := L.rows (p x)
  bound x := L.bound (p x)
  addr x := L.addr (p x)
  ok x := L.ok (p x)

theorem automatic (a : Bits R p) {L : Check Data r} (g : Uniform tape L) :
    Uniform R (transform p L) := by
  refine ⟨(rawModel a).easy g.rows,(rawModel a).easy g.bound,?_,?_⟩
  · intro T V q h i e j
    let v := fun (_ : T) (_ : Fin 0) => 0
    let b := fake (p ∘ q)
    exact (trial (a.pull h) e (v:=v) (fun _ => Poly.num _ 0)).easy
      (g.addr (project b i v) (rowEasy b i v) j)
  intro T V q h i e w y
  let b := fake (p ∘ q)
  exact (trial (a.pull h) e y).fast (g.ok (project b i w) (rowEasy b i w) (colEasy b i w))

end
end Twin.Binary
