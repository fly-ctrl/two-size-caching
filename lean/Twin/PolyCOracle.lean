import Twin.PolyCModel

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

theorem ordinary (x : Input) (i : ℕ) :
    (oracle x).input (2*i-1)=(tape x.data).input i := by
  cases i with
  | zero => rfl
  | succ i =>
    change field x (2*(i+1)-1) = if flag x.data i then 1 else 0
    have f : 2*(i+1)-1=i*2+1 := by omega
    have g (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
    rw [f]
    simp only [field,Nat.succ_ne_zero,Nat.add_sub_cancel,Nat.mul_mod_left,↓reduceIte,
      Nat.mul_div_cancel _ (show 0<2 by omega),peek_eq]
    exact g _

theorem guess_field (x : Input) (i : ℕ) :
    (oracle x).input (2*i+2)=(x.guess i).toNat := by
  change field x (2*i+2)=_
  unfold field
  rw [if_neg (by omega),if_neg (by omega),show (2*i+2-1)/2=i by omega]

variable {p : D → Input}
theorem base (h : View oracle R p) : Model tape R (fun x => (p x).data) := by
  refine ⟨fun _ => Poly.num R 0,?_⟩
  intro T V q w i e
  apply ((((Poly.num V 2).mul e).sub (Poly.num V 1)).read).congr
  intro x
  rw [(h.thenView w).input,ordinary]

theorem guess (h : View oracle R p) {i : D → ℕ} (e : Easy R i) :
    Easy R (fun x => ((p x).guess (i x)).toNat) := by
  apply ((((Poly.num R 2).mul e).add (Poly.num R 2)).read).congr
  intro x
  rw [h.input,guess_field]

def sample {r : ℕ} (u : Data) (i : ℕ) (v : Fin r → ℕ) : Env :=
  ⟨(tape u).input, fun j => Nat.casesOn j i (fun z => if h : z<r then v ⟨z,h⟩ else 0)⟩

variable {r : ℕ} {t : D → ℕ} {v : D → Fin r → ℕ}
def probes (p : D → Input) (t : D → ℕ) (v : D → Fin r → ℕ) :=
  fun x => sample (p x).data (t x) (v x)

theorem project (p : D → Input) (t : D → ℕ) (v : D → Fin r → ℕ) :
    View tape (probes p t v) (fun x => (p x).data) := same_input (fun _ => rfl)
theorem rowEasy (p : D → Input) (t : D → ℕ) (v : D → Fin r → ℕ) :
    Easy (probes p t v) t := ⟨.var 0,fun _ => rfl⟩
theorem colEasy (p : D → Input) (t : D → ℕ) (v : D → Fin r → ℕ) (j : Fin r) :
    Easy (probes p t v) (fun x => v x j) := by
  refine ⟨.var (j.val+1),fun x => ?_⟩
  change (if h : j.val<r then v x ⟨_,h⟩ else 0)=v x j
  rw [dif_pos j.isLt]

theorem probesModel (h : View oracle R p) (u : Easy R t)
    (g : ∀ j, Easy R (fun x => v x j)) : Model (probes p t v) R id := by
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
  intro T V q w i e
  exact (base h).input w e

end Counter

end
end Twin.Poly

