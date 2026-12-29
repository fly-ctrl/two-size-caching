import Twin.PledgeNear

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

def page {k} {A : Block s k} (p : Plan A) (t : ℕ) : Sheet :=
  ⟨A.out t,fun i => token ((p t).1 i) ((p t).2 i)⟩

theorem page_join {k} {A B : Block s k} (p : Plan A) (q : Plan B) (t : ℕ) :
    page (seq p q) t = (page p t).join (page q (t+A.duration)) := by
  apply congrArg (Relay.SheetFor.mk ((A.seq B).out t))
  funext i
  rcases i with i|i <;> rfl

def Entries (R : D → Env) {n : D → ℕ} {s} {A : ∀ x,Block s (n x)}
    (u : ∀ x,Plan (A x)) (t : D → ℕ) := Roll R (fun x => page (u x) (t x))

theorem Entries.next {A B : ∀ x,Block s (n x)} {a : ∀ x,Plan (A x)}
    {b : ∀ x,Plan (B x)} (h : Entries R a t)
    (g : Entries R b (fun x => t x+(A x).duration)) :
    Entries R (fun x => seq (a x) (b x)) t := by
  unfold Entries
  simp only [page_join]
  exact Roll.join h g

def recorded {k} (B : Bundle k) (D V : Row k) : Sheet :=
  ⟨Copy.group B,fun i => token (Copy.get B D i) (Copy.location B D V i)⟩

def meaning (d y l j : ℕ) :=
  2*(l+if j<y/d then d*j else 0)+(if j<y/d then 1 else 0)

theorem lookup {k} (B : Bundle k) (D V : Row k) (f : Price) :
    (recorded B D V).total f =
    ∑ i,∑ j : Fin (B.num i),f (pre B.num i.val+j.val) (B.task i) (decide (j.val=0))
      (meaning (B.task i).d (D i) (pre V i.val) j.val) := by
  change (∑ i : Σ k,Fin (B.num k),f (B.numbers.code i) (B.task i.1)
    (decide (i.2.val=0)) (token (Copy.get B D i) (Copy.location B D V i))) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases a : j.val<D i/(B.task i).d <;>
    simp [token,Copy.get,Copy.location,meaning,a]
  all_goals rfl

end
end Twin.Pledge
