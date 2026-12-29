import Twin.PolyCEngine

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

noncomputable section
open TM
variable {c : Cmd}
abbrev reel (c : Cmd) (x : Input) (s : Store) := cells (registers c) x s
abbrev pose (a : Bool) (q : Phase c) (x : Input) (s : Store) (i : ℕ) :=
  (engine c a).frame q (reel c x s) i

def along (a : Bool) (x : Input) (p : PC c × Store) :=
  pose a (.scan p.1) x p.2 0

variable (a : Bool) (x : Input) (s : Store)

theorem back (q : PC c) (i : ℕ) :
    Force (machine c a) (pose a (.back q) x s i) (pose a (.scan q) x s 0) (i+1) := by
  induction i with
  | zero =>
    exact (engine c a).single_to _ _ 0 (by intro h; contradiction)
      (by simp [engine,edges,reel,cells]) (no_write _ _) rfl
  | succ i h =>
    have e : Force (machine c a) (pose a (.back q) x s (i+1)) (pose a (.back q) x s i) 1 :=
      (engine c a).single_to _ _ 1 (by intro h; contradiction)
        (by simp [engine,edges,reel,cells]) (no_write _ _) rfl
    exact (e.seq h).mono (by omega)

theorem right (q : PC c) (b : q≠stop c) (n : ℕ)
    (v : ∀ i, i<n → stepCmd q (reel c x s i)=(.scan q,reel c x s i,2)) :
    Force (machine c a) (pose a (.scan q) x s 0) (pose a (.scan q) x s n) n := by
  induction n with
  | zero => exact Force.refl _ _
  | succ i h =>
    refine (h (fun j k => v j (by omega))).seq ?_
    exact (engine c a).single_to _ _ 2 (by intro h; contradiction)
      (by simp only [engine,edges,if_neg b,v i (Nat.lt_succ_self _)]) (no_write _ _) rfl

theorem same (q : PC c) (b : q≠stop c) (n : ℕ) (r : PC c)
    (g : stepCmd q (reel c x s n)=(.back r,reel c x s n,0)) :
    Force (machine c a) (pose a (.scan q) x s n) (pose a (.scan r) x s 0) (n+2) := by
  have e : Force (machine c a) (pose a (.scan q) x s n) (pose a (.back r) x s n) 1 :=
    (engine c a).single_to _ _ 0 (by intro h; contradiction)
      (by simp only [engine,edges,if_neg b,g]) (no_write _ _) rfl
  exact (e.seq (back a x s r n)).mono (by omega)
end

end Counter

end
end Twin.Poly

