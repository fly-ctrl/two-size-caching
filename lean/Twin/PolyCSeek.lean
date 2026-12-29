import Twin.PolyCTracks

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def Test.spot (s : Store) : Test → ℕ
  | .pos _ => 0
  | .lt i j => min (s.reg i) (s.reg j)
  | .bit k | .blank k | .guess k => s.reg k

def Test.here {K : ℕ} (z : Letter K) : Test → Bool
  | .pos _ => true
  | .lt i j => z.mark i || z.mark j
  | .bit k | .blank k | .guess k => z.mark k

def Test.pass {K : ℕ} (z : Letter K) : Test → Bool
  | .pos k => !z.mark k
  | .lt _ j => !z.mark j
  | .bit _ => z.orig.getD false
  | .blank _ => z.orig.isNone
  | .guess _ => z.aux

variable {K n i : ℕ} {s : Store}

theorem Test.cost (t : Test) (a : s.small n) : t.spot s≤n := by
  cases t with
  | pos => exact Nat.zero_le _
  | lt i j => exact (min_le_left _ _).trans (a i)
  | bit | guess | blank => exact a _

theorem Test.earlier (t : Test) (x : Input) (e : t.last<K) (u : i<t.spot s) :
    t.here (cells K x s i)=false := by
  cases t with
  | pos => exact (Nat.not_lt_zero _ u).elim
  | lt k l =>
    change max k l<K at e
    change i<min (s.reg k) (s.reg l) at u
    rw [here,mark_at _ _ _ (max_lt_iff.mp e).1,mark_at _ _ _ (max_lt_iff.mp e).2]
    simp only [decide_eq_false_iff_not,Bool.or_eq_false_iff]
    omega
  | bit k | blank k | guess k =>
    change i<s.reg k at u
    change k<K at e
    rw [here,mark_at _ _ _ e,decide_eq_false_iff_not]
    omega

theorem Test.found (t : Test) (x : Input) (s : Store) (e : t.last<K) :
    t.here (cells K x s (t.spot s))=true := by
  cases t with
  | pos => rfl
  | lt k l =>
    change max k l<K at e
    rw [here,mark_at _ _ _ (max_lt_iff.mp e).1,mark_at _ _ _ (max_lt_iff.mp e).2]
    simp [spot]
    omega
  | bit k | blank k | guess k =>
    change k<K at e
    rw [here,mark_at _ _ _ e,decide_eq_true_eq]
    rfl

theorem Test.answer (t : Test) (x : Input) (s : Store) (e : t.last<K) :
    t.pass (cells K x s (t.spot s))=t.eval x s := by
  cases t with
  | pos k =>
    change k<K at e
    rw [pass,mark_at _ _ _ e,eval]
    apply Bool.eq_iff_iff.mpr
    simp [spot]
    exact decide_eq_false_iff_not.trans Nat.pos_iff_ne_zero.symm
  | lt k l =>
    change max k l<K at e
    rw [pass,mark_at _ _ _ (max_lt_iff.mp e).2,eval]
    apply Bool.eq_iff_iff.mpr
    simp [spot]
  | blank k =>
    apply Bool.eq_iff_iff.mpr
    simp [pass,spot,cells,eval]
  | bit k => rw [eval,peek_eq,List.getD_eq_getElem?_getD]; rfl
  | guess k => rfl

end Counter

end
end Twin.Poly
