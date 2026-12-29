import Twin.PolyTableau

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

def state (w : ℕ → ℕ) (N t : ℕ) := w (cellAddr N t 0)
def head (w : ℕ → ℕ) (N t : ℕ) := w (cellAddr N t 1)
def symbol (w : ℕ → ℕ) (N t i : ℕ) := w (cellAddr N t (i+5))
def seen (w : ℕ → ℕ) (N t : ℕ) := w (cellAddr N t 2)
def write (w : ℕ → ℕ) (N t : ℕ) := w (cellAddr N t 3)
def dir (w : ℕ → ℕ) (N t : ℕ) := w (cellAddr N t 4)
def rebuild (w : ℕ → ℕ) (N t : ℕ) : Config :=
  ⟨state w N t,head w N t,fun i => if i<N then symbol w N t i else 0⟩

variable {M : Machine} {x : Data} {T : ℕ} {w : ℕ → ℕ}

theorem local_iff (M : Machine) (x : Data) (T N t i : ℕ) (w : ℕ → ℕ) :
    localTest M x T t i (w ∘ readAt N t i) ↔
    (t=0 → state w N t=M.start ∧ head w N t=0 ∧ symbol w N t i=initial x i) ∧
    (t=T → state w N t ∈ M.final) ∧
    (t<T → (i=head w N t → symbol w N t i=seen w N t) ∧
      M.permit (state w N t) (seen w N t) (state w N (t+1)) (write w N t) (dir w N t) ∧
      head w N (t+1)=move (head w N t) (dir w N t) ∧
      symbol w N (t+1) i=if i=head w N t then write w N t else symbol w N t i) := by
  rfl

theorem query.start (a : query M x T w) :
    rebuild w (width x T) 0=M.first x := by
  have e := ((local_iff _ _ _ _ _ _ _).mp (a 0 (Nat.zero_le _) 0 (pos _ _))).1 rfl
  unfold rebuild Machine.first
  rw [e.1,e.2.1]
  congr 1
  funext i
  split
  · next h => exact ((local_iff _ _ _ _ _ _ _).mp (a 0 (Nat.zero_le _) i h)).1 rfl |>.2.2
  next h =>
    unfold initial
    rw [if_neg (by unfold width at h; omega)]

theorem query.head (a : query M x T w) (t : ℕ) (b : t≤T) :
    TM.head w (width x T) t≤t := by
  induction t with
  | zero =>
    exact (congrArg Config.head a.start).le
  | succ i ih =>
    have e := ((local_iff _ _ _ _ _ _ _).mp (a i (Nat.le_of_lt b) 0 (pos _ _))).2.2 b
    exact e.2.2.1.trans_le ((move_le _ _).trans (Nat.succ_le_succ (ih (Nat.le_of_lt b))))

theorem query.done (a : query M x T w) :
    (rebuild w (width x T) T).state ∈ M.final :=
  ((local_iff _ _ _ _ _ _ _).mp (a T le_rfl 0 (pos _ _))).2.1 rfl

end TM

end
end Twin.Poly

