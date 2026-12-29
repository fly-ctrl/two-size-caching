import Twin.CollarOutput

namespace Twin.Collar
open Finset Direct

open Poly
variable {D : Type} {R : D → Env} {r : ℕ} (m : ℕ) (L : Check D r)

def prolong : Check D r :=
  ⟨fun x => L.rows x + m,L.bound,L.addr,
    fun x i a => i<L.rows x → L.ok x i a⟩

theorem standard (h : Uniform R L) : Uniform R (prolong m L) := by
  refine ⟨h.rows.add (num R m),h.bound,h.addr,?_⟩
  intro T V p u i e a b
  exact (e.lt (u h.rows)).imp (h.ok u e b)

theorem same (x : D) : (prolong m L).accept x ↔ L.accept x := by
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  constructor
  · intro h i
    exact h ⟨i.val,i.isLt.trans_le (Nat.le_add_right _ _)⟩ i.isLt
  intro h i e
  exact h ⟨i.val,e⟩

variable {A : Language}
theorem from_machine (h : TM.NP A) :
    ∃ (n t : Data → ℕ) (G : ∀ x,Graph (n x)),Matrix tape G ∧ Easy tape t ∧
      (∀ x,0<n x) ∧ (∀ x,m<t x) ∧ (∀ x,A x ↔ (G x).Independent (t x)) := by
  obtain ⟨d,U,w,c⟩ := TM.local_np h
  let P := prolong m U
  have a := standard m U w
  refine ⟨P.nodes,fun x => P.rows x+1,P.graph,a.graph,a.rows.succ,
    fun _ => Nat.succ_pos _,fun _ => Nat.lt_succ_of_le (Nat.le_add_left _ _),?_⟩
  intro x
  exact (c x).trans ((same m U x).symm.trans (P.accepts_iff x))

end Twin.Collar
