import Twin.PolyCTouch

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {c : Cmd} (a : Bool) (x : Input)

theorem Act.cost (p : Act) {s : Store} {n : ℕ} (u : s.small n) : p.spot s≤n := by
  cases p with
  | skip => exact Nat.zero_le _
  | up | down | put => exact u _

theorem stop_here (s : Store) : advance x (stop c,s)=(stop c,s) := by
  apply Prod.ext
  · apply PC.ext
    rfl
  rfl

theorem advance_step (p : PC c × Store) {m : ℕ} (h : p.2.small m) :
    Force (machine c a) (along a x p) (along a x (advance x p)) (m*2+4) := by
  obtain ⟨q,s⟩ := p
  change s.small m at h
  by_cases u : q=stop c
  · subst q
    rw [stop_here]
    exact (Force.refl _ _).mono (Nat.zero_le _)
  cases y : q.inst.jump with
  | none =>
    have e := q.inst.op.cost h
    have g := (action_right a x s q u y).seq (act a x s q u y)
    have v : q.inst.dest x s=q.inst.yes := by simp [Inst.dest,Inst.passed,y]
    unfold advance along
    dsimp only
    rw [v]
    exact g.mono (by omega)
  | some t =>
    have e := t.cost h
    unfold advance along
    dsimp only
    rw [q.simple y]
    exact (branch a x s q u y).mono (by omega)

theorem size_iter (p : PC c × Store) {m : ℕ} (h : p.2.small m) (n : ℕ) :
    ((advance x)^[n] p).2.small (m+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact Act.small _ ih

theorem simulate (p : PC c × Store) (h : p.2.small 0) (n k : ℕ) (e : k≤n) :
    Force (machine c a) (along a x p) (along a x ((advance x)^[k] p))
      (k*(n*2+4)) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact Force.refl _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have u := size_iter x p h k
    exact (ih (by omega)).seq (advance_step a x _ (u.mono (by omega)))

theorem verified {u : Store} {n : ℕ} (g : Exec x c init u n) :
    Force (machine c a) (pose a (.scan (entry c)) x init 0)
      (pose a (.scan (stop c)) x u 0) (n*(n*2+4)) := by
  obtain ⟨k,e,h⟩ := from_init g
  have v := simulate a x (entry c,init) initial_small n k e
  rw [h] at v
  exact v.mono (Nat.mul_le_mul_right _ e)

end Counter

end
end Twin.Poly

