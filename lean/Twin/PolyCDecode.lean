import Twin.PolyCHead

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {c : Cmd}

theorem PC.test {q : PC c} {t : Test} (h : q.inst.jump=some t) : t.last < registers c := by
  have y := q.fits
  unfold Inst.last at y
  rw [h] at y
  exact (max_lt_iff.mp y).2
theorem PC.action (q : PC c) : q.inst.op.last < registers c :=
  (max_lt_iff.mp q.fits).1

variable (a : Bool) (x : Input) (s : Store) (q : PC c)
theorem branch (b : q≠stop c) {t : Test} (p : q.inst.jump=some t) :
    Force (machine c a) (pose a (.scan q) x s 0)
      (pose a (.scan (q.inst.dest x s)) x s 0) (t.spot s+(t.spot s+2)) := by
  have f := PC.test p
  apply (right a x s q b (t.spot s) ?_).seq
  · apply same a x s q b
    simp only [stepCmd,p,reel,t.found _ _ f,↓reduceIte,t.answer _ _ f,Inst.dest,Inst.passed]
  intro i e
  simp only [stepCmd,p,reel,t.earlier _ f e,Bool.false_eq_true,↓reduceIte]

theorem act_found (r : Act) (h : r.last<registers c) :
    r.here (reel c x s (r.spot s))=true := by
  cases r with
  | skip => rfl
  | put k | up k | down k =>
    change k<registers c at h
    rw [Act.here,mark_at _ _ _ h,decide_eq_true_eq]
    rfl

theorem action_right (b : q≠stop c) (p : q.inst.jump=none) :
    Force (machine c a) (pose a (.scan q) x s 0)
      (pose a (.scan q) x s (q.inst.op.spot s)) (q.inst.op.spot s) := by
  apply right a x s q b
  intro i e
  have h := q.action
  simp only [stepCmd,p,reel]
  suffices q.inst.op.here (cells (registers c) x s i)=false by rw [this]; rfl
  generalize q.inst.op=r at *
  cases r with
  | skip => exact (Nat.not_lt_zero _ e).elim
  | put k | up k | down k =>
    change k<registers c at h
    change i<s.reg k at e
    rw [Act.here,mark_at _ _ _ h,decide_eq_false_iff_not]
    omega

theorem at_action (p : q.inst.jump=none) :
    let z := reel c x s (q.inst.op.spot s)
    stepCmd q z=perform q z q.inst.op := by
  simp only [stepCmd,p,act_found _ _ _ q.action,↓reduceIte]

end Counter

end
end Twin.Poly

