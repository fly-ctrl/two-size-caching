import Twin.PaceTrack

namespace Twin.Pace
open Finset Poly
noncomputable section

open Counter
variable {c : Cmd} {x : Data}

def simulate (c : Cmd) (x : Data) (t : ℕ) :=
  (Counter.advance (input x))^[t] (entry c,init)

theorem sim (i t : ℕ) :
    watch c x i t=observe i (simulate c x t) ∧
    (simulate c x t).2.clear (registers c) ∧
    (simulate c x t).2.small t := by
  induction t with
  | zero =>
    exact ⟨rfl,initial_empty.mono (Nat.zero_le _),initial_small⟩
  | succ t ih =>
    let p := (simulate c x t).1
    have a : p.inst.op.last<registers c :=
      (le_max_left _ _).trans_lt p.fits
    have f : simulate c x (t+1)=Counter.advance (input x) (simulate c x t) :=
      Function.iterate_succ_apply' _ _ _
    have g : watch c x i (t+1)=Cell.tick i x (watch c x i t) :=
      Function.iterate_succ_apply' _ _ _
    rw [g,f,ih.1,tick_eq i _ ih.2.1]
    exact ⟨rfl,Act_clear _ ih.2.1 a,Act.small _ ih.2.2⟩

theorem stop_steady (u : Store) (t : ℕ) :
    (Counter.advance (input x))^[t] (stop c,u)=(stop c,u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext (PC.ext _)
    · rfl
    rfl

theorem printed {y : Data} {n m : ℕ} (p : Exec (input x) c init (Counter.result y) n)
    (h : n≤m) (i : ℕ) :
    (watch c x i m).label=stop c ∧ (watch c x i m).bit=y[i]? := by
  obtain ⟨t,u,e⟩ := from_init p
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (u.trans h)
  rw [(sim i (t+a)).1,simulate,Nat.add_comm,Function.iterate_add_apply,e,stop_steady]
  exact ⟨rfl,rfl⟩

theorem bounded (i t : ℕ) (j : Fin (registers c)) :
    (watch c x i t).reg j ≤ t := by
  rw [(sim i t).1]
  exact (sim (x:=x) (c:=c) i t).2.2 _

end
end Twin.Pace
