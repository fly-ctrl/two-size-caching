import Twin.RelayInventory

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {F : File} {s : Spec} {b : Bool} {w : ℕ → ℕ}

instance (F : File) (w : ℕ → ℕ) (t i : ℕ) : Decidable (mark F w t i) :=
  inferInstanceAs (Decidable (_=1))

def ask (F : File) (b : Bool) (w : ℕ → ℕ) (t i : ℕ) :=
  b=true ∧ i=F.sym t ∨ mark F w (t+1) i

instance (F : File) (b : Bool) (w : ℕ → ℕ) (t i : ℕ) : Decidable (ask F b w t i) := by
  unfold ask
  infer_instance

def volume (F : File) (b : Bool) (w : ℕ → ℕ) (t : ℕ) :=
  ∑ i : Fin F.n,if ask F b w t i.val then F.size i.val else 0
def total (F : File) (s : Spec) (w : ℕ → ℕ) :=
  ∑ t : Fin F.m,if mark F w t.val (F.sym t.val) then 0 else s.fee (F.size (F.sym t.val))

theorem holding (t : ℕ) (i : Fin F.n) :
    mark F w t i.val ↔ status F w t i=true := by
  simp [mark,status]

theorem at_service (h : F.W.Ok) (t : Fin F.m) (i : Fin F.n) :
    ask F b w t.val i.val ↔ (F.W.input h).needs b (status F w) t i := by
  rw [ask,sym_get F h]
  exact or_congr (and_congr Iff.rfl Fin.ext_iff.symm) (holding _ _)

theorem volume_eq (h : F.W.Ok) (t : Fin F.m) :
    volume F b w t.val=(F.W.input h).usage b (status F w) t := by
  classical
  unfold volume Input.usage
  refine sum_congr rfl fun i _ => if_congr (at_service h t i) (size_get _ i) rfl

theorem total_eq (h : F.W.Ok) :
    total F s w=(F.W.input h).cost s (status F w) := by
  unfold total Input.cost
  apply sum_congr rfl
  intro t _
  rw [sym_get F h]
  exact if_congr (holding _ _) rfl (congrArg s.fee (size_get _ _))

end
end Twin.Relay
