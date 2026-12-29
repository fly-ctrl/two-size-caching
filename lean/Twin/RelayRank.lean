import Twin.RelayAssembly

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def label (w d : ℕ) (b : Bool) : Price := fun i j h _ =>
  (if b then 5*(j.r*(w+1)+j.j)+(if h then 1 else 2)
   else 5*(j.l*(w+1)+j.i)+(if h then 4 else 3))*(d*2)+(2*i+(if b then 1 else 0))

def line (s : Spec) (A : Sheet) (w : ℕ) := (A.A.print s w).raw

theorem key_eq (s : Spec) (A : Sheet) (w : ℕ) (i : A.A.N.Id) (b : Bool) :
    Rank.key (A.A.print s w).tag A.A.N.num.events (i,b) =
    label w A.A.N.count b (A.A.N.num.code i) (A.A.N.job i) (A.A.lead i) (A.load i) := by
  change (A.A.print s w).tag (i,b)*Fintype.card (A.A.N.Id × Bool) +
    A.A.N.num.events.code (i,b)=_
  rw [Fintype.card_prod,Fintype.card_bool]
  rfl

def ahead (w d y : ℕ) : Price := fun i j h z =>
  (if label w d true i j h z<y then 1 else 0)+(if label w d false i j h z<y then 1 else 0)

def rank (A : Sheet) (w : ℕ) (b : Bool) : Price := fun i j h z =>
  A.total (ahead w A.A.N.count (label w A.A.N.count b i j h z))

theorem rank_eq (s : Spec) (A : Sheet) (w : ℕ) (i : A.A.N.Id) (b : Bool) :
    (line s A w).atTime (i,b) =
      rank A w b (A.A.N.num.code i) (A.A.N.job i) (A.A.lead i) (A.load i) := by
  change Rank.pos (A.A.print s w).tag A.A.N.num.events (i,b)=_
  simp only [Rank.pos,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,key_eq]
  rfl

variable {A : D → Sheet} {w d y : D → ℕ}

theorem label_rate (v : Easy R w) (c : Easy R d) (b : Bool) :
    Rate R (fun x => label (w x) (d x) b) := by
  intro T V q a i j h z e g f l
  have m := (a v).succ
  have u := (a c).mul (num _ 2)
  have p := ((num V 2).mul e).add (num _ (if b then 1 else 0))
  cases b
  · exact ((((num V 5).mul ((g.l.mul m).add g.i)).add (f.ite (num _ 4) (num _ 3))).mul u).add p
  · exact ((((num V 5).mul ((g.r.mul m).add g.j)).add (f.ite (num _ 1) (num _ 2))).mul u).add p

theorem ahead_rate (v : Easy R w) (c : Easy R d) (k : Easy R y) :
    Rate R (fun x => ahead (w x) (d x) (y x)) := by
  intro T V q a i j h z e g f l
  exact (((label_rate v c true a e g f l).lt (a k)).bit).add
    (((label_rate v c false a e g f l).lt (a k)).bit)

theorem Roll.rank (b : Roll R A) (v : Easy R w) (c : Bool) :
    Rate R (fun x => Relay.rank (A x) (w x) c) :=
  fun {_ _ _} a {_ _ _ _} e g f l =>
    b a (ahead_rate (a v) (a b.count) (label_rate v b.count c a e g f l))

end
end Twin.Relay

