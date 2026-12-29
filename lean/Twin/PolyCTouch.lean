import Twin.PolyCDecode

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
variable {c : Cmd} (a : Bool) (x : Input) (s : Store) (q : PC c)

theorem emit (b : q≠stop c) (p : q.inst.jump=none) {k : ℕ} {v : Bool}
    (e : q.inst.op=Act.put k v) :
    Force (machine c a) (pose a (.scan q) x s (s.reg k))
      (pose a (.scan q.inst.yes) x (s.put k v) 0) (s.reg k+2) := by
  have g := at_action x s q p
  simp only [e,Act.spot,perform] at g
  have y : Force (machine c a) (pose a (.scan q) x s (s.reg k))
      (pose a (.back q.inst.yes) x (s.put k v) (s.reg k)) 1 :=
    (engine c a).single_to _ _ 0 (by intro h; contradiction)
      (by simp only [engine,edges,if_neg b,g]) (print_cell _ _ _ _ _) rfl
  exact (y.seq (back _ _ _ _ _)).mono (by omega)

theorem repaint (b : q≠stop c) {k d : ℕ} (e : q.inst.op.last=k)
    (g : stepCmd q (reel c x s (s.reg k)) =
      (.paint q,(reel c x s (s.reg k)).alter k false,d)) :
    Force (machine c a) (pose a (.scan q) x s (s.reg k))
      (pose a (.scan q.inst.yes) x (s.set k (move (s.reg k) d)) 0) (s.reg k+4) := by
  let i := move (s.reg k) d
  let L := missing (registers c) x s k
  let B := engine c a
  have h : Force (machine c a) (pose a (.scan q) x s (s.reg k))
      (B.frame (.paint q) L i) 1 :=
    B.single_to _ _ d (by intro h; contradiction)
      (by simp only [B,engine,edges,if_neg b,g]) (unmark _ _ _ _) rfl
  have u : Force (machine c a) (B.frame (.paint q) L i)
      (pose a (.back q.inst.yes) x (s.set k i) i) 1 :=
    B.single_to _ _ 0 (by intro h; contradiction)
      (by simp only [B,engine,edges,e,L]) (mark _ _ _ _ _) rfl
  have w : i≤s.reg k+1 := move_le _ _
  exact ((h.seq u).seq (back _ _ _ _ _)).mono (by omega)

theorem act (b : q≠stop c) (p : q.inst.jump=none) :
    let op := q.inst.op
    Force (machine c a) (pose a (.scan q) x s (op.spot s))
      (pose a (.scan q.inst.yes) x (op.tick s) 0) (op.spot s+4) := by
  have g := at_action x s q p
  dsimp only
  cases e : q.inst.op with
  | skip =>
    simp only [e,Act.spot,perform] at g
    exact (same a x s q b 0 q.inst.yes g).mono (show 2≤4 by decide)
  | put k v => exact (emit a x s q b p e).mono (Nat.add_le_add_left (by decide) _)
  | up k =>
    simp only [e,Act.spot,perform] at g
    exact repaint a x s q b (by rw [e]; rfl) g
  | down k =>
    simp only [e,Act.spot,perform] at g
    exact repaint a x s q b (by rw [e]; rfl) g

end Counter

end
end Twin.Poly
