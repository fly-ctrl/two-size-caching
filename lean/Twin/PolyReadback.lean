import Twin.PolyPrefix

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Grid
variable (G : Grid D) (x : D) (w : ℕ → ℕ)
def pick (i : Fin (G.width x)) := decide (w i.val=1)

theorem read (a : G.checker.good x w) (t : Fin (G.slots x+1)) (i : ℕ)
    (u : i≤G.width x) :
    w (G.top x t.val i)=G.record x (G.pick x w) t.val i := by
  have h := ((G.good x w).mp a).2 t
  induction i with
  | zero =>
    rw [record,Row.pre_zero]
    have c := (h ⟨0,G.pos x⟩).2.1 rfl
    exact c
  | succ i ih =>
    let j : Fin (G.width x) := ⟨i,u⟩
    have m := (h ⟨i,(show i<G.width x from u).trans (Nat.lt_succ_self _)⟩).2.2.1 u
    change w (G.locations x t.val i 2)=w (G.locations x t.val i 1)+
      G.term x t.val i (decide (w (G.locations x t.val i 0)=1)) at m
    obtain ⟨b,c,d⟩ := G.loc_eq x t.val i
    rw [b,c,d,ih (Nat.le_of_lt u)] at m
    exact m.trans (Row.pre_step _ j).symm

theorem exact_check : G.yes x ↔ G.checker.accept x := by
  rw [yes_iff]
  constructor
  · rintro ⟨p,q,b⟩
    exact ⟨_,G.supply x q p b⟩
  rintro ⟨w,a⟩
  have h := ((G.good x w).mp a).2
  refine ⟨(h ⟨0,Nat.succ_pos _⟩ ⟨0,G.pos x⟩).1,G.pick x w,?_⟩
  intro t
  have c := (h t ⟨G.width x,Nat.lt_succ_self _⟩).2.2.2 rfl
  change G.finish x t.val (w (G.top x t.val (G.width x))) at c
  rw [G.read x w a _ _ le_rfl,record,Row.pre_all] at c
  exact c
end Grid

end
end Twin.Poly

