import Twin.PolyPicker

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Check
variable {r : ℕ} (L : Check D r) (x : D)

def link (z : ℕ) (j : Fin r) := L.addr x (L.row x z) j
def agrees (z y : ℕ) :=
  ∀ j k, L.link x z j=L.link x y k → L.answer x z j=L.answer x y k
def valid (z : ℕ) :=
  z ≠ 0 → L.ok x (L.row x z) (L.answer x z) ∧ L.agrees x z z
def pair (i j : Fin (L.nodes x)) :=
  L.bucket x i ≠ L.bucket x j ∧ L.valid x i.val ∧ L.valid x j.val ∧
  (i.val≠0 → j.val≠0 → L.agrees x i.val j.val)
noncomputable def graph := conflict (L.pair x)

theorem sym (i j : Fin (L.nodes x)) (b : L.pair x i j) : L.pair x j i := by
  refine ⟨b.1.symm,b.2.2.1,b.2.1,?_⟩
  intro f g k l e
  exact (b.2.2.2 g f l k e.symm).symm

theorem selector : (L.graph x).Independent (L.rows x+1) ↔
    ∃ p : Fin (L.rows x+1) → Fin (L.nodes x), (∀ i, L.bucket x (p i)=i) ∧
      ∀ i j, i≠j → L.pair x (p i) (p j) :=
  representative (L.sym x) (L.bucket x) fun _ _ a => a.1

theorem represented (w : ℕ → ℕ) (b : ∀ i, w i≤L.bound x) (i : Fin (L.rows x+1)) :
    ∃ j : Fin (L.nodes x), L.bucket x j=i ∧ (j.val≠0 →
      ∀ k, L.answer x j.val k=w (L.link x j.val k)) := by
  cases i using Fin.cases with
  | zero => exact ⟨⟨0,Nat.succ_pos _⟩,Fin.ext rfl,fun h => (h rfl).elim⟩
  | succ t =>
    obtain ⟨j,h,e,g⟩ := L.represent x t (fun k => w (L.addr x t.val k)) (fun _ => b _)
    refine ⟨j,Fin.ext ?_,?_⟩
    · change L.color x j.val=t.val+1
      rw [color,if_neg h,e]
    intro _ k
    rw [g,link,e]

theorem complete (a : L.accept x) : (L.graph x).Independent (L.rows x+1) := by
  obtain ⟨w,b,g⟩ := a
  choose p f e using L.represented x w b
  have z (i j : Fin (L.rows x+1)) (u : (p i).val≠0) (v : (p j).val≠0) :
      L.agrees x (p i).val (p j).val := by
    intro k l y
    rw [e i u,e j v,y]
  have d (i) : L.valid x (p i).val := by
    intro h
    refine ⟨?_,z i i h h⟩
    rw [funext (e i h)]
    exact g ⟨_,L.row_lt _ _ h⟩
  exact (L.selector x).mpr ⟨p,f,fun i j h => ⟨by rw [f,f]; exact h,d i,d j,z i j⟩⟩
end Check

end
end Twin.Poly
