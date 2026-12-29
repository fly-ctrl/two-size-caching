import Twin.RelayRank

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def get (A : Sheet) (f : Price) (k : Fin A.A.N.count) :=
  let i := A.A.N.num.bij.symm k
  f (A.A.N.num.code i) (A.A.N.job i) (A.A.lead i) (A.load i)
def column (A : Sheet) (f : Price) := List.ofFn (get A f)

theorem get_eq (A : Sheet) (f : Price) (k : Fin A.A.N.count) :
    get A f k = A.total (fun i j b z => if i=k.val then f i j b z else 0) := by
  have h : A.A.N.num.code (A.A.N.num.bij.symm k)=k.val :=
    congrArg Fin.val (A.A.N.num.bij.apply_symm_apply k)
  unfold Sheet.total
  rw [sum_eq_single (A.A.N.num.bij.symm k)]
  · exact (if_pos h).symm
  · exact fun i _ e => if_neg fun g => e (A.A.N.num.unique (g.trans h.symm))
  simp

variable {A : D → Sheet} {w z : D → ℕ} {f : D → Price}

theorem Roll.fields (b : Roll R A) (u : Rate R f) :
    Flat R (fun x => column (A x) (f x)) := by
  apply flat_of b.count
  intro T V p h i e
  simp only [get_eq]
  apply b h
  intro T' V' q v j l c y g r n m
  exact (g.eq (v e)).ite (u (h.thenView v) g r n m) (num _ 0)

def names (A : Sheet) (w t : ℕ) :=
  A.total (fun i j h z =>
    if t=rank A w false i j h z ∨ t=rank A w true i j h z then i else 0)

theorem Roll.names (a : Roll R A) (v : Easy R w) (u : Easy R z) :
    Easy R (fun x => Relay.names (A x) (w x) (z x)) := by
  unfold Relay.names
  apply a.on
  intro T V q h i j b z e l m t
  exact (((h u).eq (a.rank v false h e l m t)).or
    ((h u).eq (a.rank v true h e l m t))).ite e (num _ 0)

theorem read_name {s : Spec} {A : Sheet} {w : ℕ} (a : (line s A w).Word s)
    (t : Fin (Line.length A.A.N.Id)) : names A w t.val=A.A.N.num.code (a.req t) := by
  unfold names Sheet.total
  simp only [← rank_eq s]
  have p := a.twice t
  simp only [unL,unR] at p
  classical
  simp [← p]

theorem Roll.raw {s} (a : Roll R A) (v : Easy R w)
    (g : ∀ x,(line s (A x) (w x)).Word s) :
    Raw R (fun x => Wire.encode (g x).input (A x).A.N.num) := by
  refine ⟨a.fields (f:=fun _ _ j _ _ => j.d)
    (fun {_ _ _} _ {_ _ _ _} _ h _ _ => h.d),?_⟩
  apply flat_of (n:=fun x => Line.length (A x).A.N.Id) (a.count.mul (num _ 2))
  intro T V p h i m
  exact ((a.pull h).names (h v) m).congr fun x => read_name (g _) (i x)

theorem Roll.path (s : Spec) (a : Roll R A) (v : Easy R w) :
    Raw R (fun x => catalog (A x).A.N.num (line s (A x) (w x))) := by
  refine ⟨a.fields (f:=fun _ _ j _ _ => j.d)
    (fun {_ _ _} _ {_ _ _ _} _ h _ _ => h.d),?_⟩
  have h (c : Bool) : Flat R (fun x =>
      List.ofFn (fun i => (line s (A x) (w x)).atTime ((A x).A.N.num.bij.symm i,c))) := by
    simp only [rank_eq s]
    exact a.fields (a.rank v c)
  exact (h false).app (h true)

end
end Twin.Relay

