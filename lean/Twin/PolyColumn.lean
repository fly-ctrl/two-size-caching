import Twin.PolyEvent

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def fill (N : Net) (f : Pay) (k : Fin N.count) :=
  let i := N.num.bij.symm k
  f (N.num.code i) (N.job i)
def column (N : Net) (f : Pay) := List.ofFn (fill N f)

theorem fill_eq (N : Net) (f : Pay) (k : Fin N.count) :
    fill N f k = tally N (fun i j => if i=k.val then f i j else 0) := by
  have h : N.num.code (N.num.bij.symm k)=k.val :=
    congrArg Fin.val (N.num.bij.apply_symm_apply k)
  unfold tally
  rw [sum_eq_single (N.num.bij.symm k)]
  · exact (if_pos h).symm
  · exact fun i _ e => if_neg fun g => e (N.num.unique (g.trans h.symm))
  simp

variable {N : D → Net} {f : D → Pay} {w : D → ℕ}

theorem Reads.fill (a : Reads R N) (b : Cost R f) :
    Values R (n:=fun x => (N x).count) (fun x => Poly.fill (N x) (f x)) := by
  intro T V p h i e
  simp only [fill_eq]
  apply a h
  intro T' V' q v j l g r
  exact (g.eq (v e)).ite (b (h.thenView v) g r) (num _ 0)

theorem Reads.column (a : Reads R N) (b : Cost R f) :
    Flat R (fun x => Poly.column (N x) (f x)) := flat_of a.count (a.fill b)

theorem demand (R : D → Env) : Cost R (fun _ _ j => j.d) :=
  fun {_ _ _} _ {_ _} _ g => g.d

def requests (N : Net) (w : ℕ) (t : ℕ) :=
  tally N (fun i j =>
    if t=moment N w false i j ∨ t=moment N w true i j then i else 0)

theorem Reads.requests (a : Reads R N) (b : Easy R w) {y : D → ℕ} (c : Easy R y) :
    Easy R (fun x => Poly.requests (N x) (w x) (y x)) := by
  unfold Poly.requests
  apply a.sum
  intro T V q h i j e l
  exact (((h c).eq (a.moment b false h e l)).or
    ((h c).eq (a.moment b true h e l))).ite e (num _ 0)

theorem unL {I : Type} (L : Line I) (i : I) : L.l i=L.atTime (i,false) := rfl
theorem unR {I : Type} (L : Line I) (i : I) : L.r i=L.atTime (i,true) := rfl

theorem req_spec {N : Net} {w : ℕ} {s : Spec} (a : (N.splitLine w).Word s)
    (t : Fin (Line.length N.Id)) : requests N w t.val = N.num.code (a.req t) := by
  unfold requests tally
  simp only [← moment_eq]
  have p := a.twice t
  simp only [unL,unR] at p
  classical
  simp [← p]

end
end Twin.Poly
