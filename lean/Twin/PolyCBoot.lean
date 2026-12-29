import Twin.PolyCSimulate

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

noncomputable section
open TM
def blank (c : Cmd) (x : Data) (i : ℕ) := bare (registers c) x[i]?
def emptyGuess (x : Data) : Input := ⟨x,fun _ => false⟩
def beginAt (c : Cmd) (a : Bool) : Phase c := if a then .guess else .scan (entry c)

theorem firstTape (c : Cmd) (x : Data) :
    Function.update (blank c x) 0 ((blank c x 0).first) =
    reel c (emptyGuess x) init := by
  funext i
  cases i with
  | zero =>
    rw [Function.update_self]
    rfl
  | succ i =>
    rw [Function.update_of_ne (Nat.succ_ne_zero _)]
    simp [blank,bare,reel,emptyGuess,cells,init]

theorem booting (c : Cmd) (a : Bool) (x : Data) :
    Force (machine c a) ((machine c a).first x)
      (pose a (beginAt c a) (emptyGuess x) init 0) 1 := by
  have h : (machine c a).first x=(engine c a).frame .boot (blank c x) 0 :=
    config_eq rfl rfl fun i => (original _ _).symm
  rw [h]
  exact (engine c a).single_to _ _ 0 (by intro e; contradiction)
    rfl (firstTape c x) rfl

def verdict (c : Cmd) (a : Bool) (s : Store) : Phase c :=
  if s.reg 0=0 then (if a then .win else .sweep) else .lose
def finish (a : Bool) (c : Cmd) (x : Input) (s : Store) := pose a (verdict c a s) x s 0

theorem last (c : Cmd) (a : Bool) (x : Input) (s : Store) :
    Force (machine c a) (pose a (.scan (stop c)) x s 0) (finish a c x s) 1 := by
  exact (engine c a).single_to _ _ 0 (by intro g; contradiction)
    (by simp [engine,edges,verdict,reel,mark_at _ _ _ (reg_pos c)]) (no_write _ _) rfl

theorem state_iff (c : Cmd) (x : Input) (s : Store) :
    (finish true c x s).state ∈ (machine c true).final ↔ s.reg 0=0 := by
  have h := (engine c true).accept (verdict c true s) (reel c x s) 0
  rw [finish,pose,machine,h]
  simp [verdict,engine]

theorem terminal {c : Cmd} {x : Input} {s : Store} {e : Config} {n : ℕ}
    (g : Walk (machine c true) (finish true c x s) e n) :
    e=finish true c x s := by
  refine (engine c true).stopped _ _ ?_ g
  change edges true (verdict c true s) _=∅
  unfold verdict
  split <;> rfl
end

end Counter

end
end Twin.Poly
