import Twin.PolyFlat

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def key (w d : ℕ) (b : Bool) : Pay := fun i j =>
  (if b then 2*(j.r*(w+1)+j.j) else 2*(j.l*(w+1)+j.i)+1)*(d*2) +
    (2*i + if b then 1 else 0)

theorem key_eq (N : Net) (w : ℕ) (i : N.Id) (b : Bool) :
    Rank.key (N.tag w) N.num.events (i,b) = key w N.count b (N.num.code i) (N.job i) := by
  change N.tag w (i,b)*Fintype.card (N.Id × Bool) + N.num.events.code (i,b)=_
  simp only [Fintype.card_prod,Fintype.card_bool]
  rfl

def below (w d y : ℕ) : Pay := fun i j =>
  (if key w d true i j < y then 1 else 0) + (if key w d false i j < y then 1 else 0)
def moment (N : Net) (w : ℕ) (b : Bool) : Pay := fun i j =>
  tally N (below w N.count (key w N.count b i j))

theorem moment_eq (N : Net) (w : ℕ) (i : N.Id) (b : Bool) :
    (N.splitLine w).atTime (i,b)=moment N w b (N.num.code i) (N.job i) := by
  change Rank.pos (N.tag w) N.num.events (i,b)=_
  simp only [Rank.pos,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,key_eq]
  rfl

variable {N : D → Net} {w d y : D → ℕ}

theorem fixedKey (a : Easy R w) (c : Easy R d) (b : Bool) :
    Cost R (fun x => key (w x) (d x) b) := by
  intro T V q h i j e l
  have u := (h a).succ
  have g := (h c).mul (num _ 2)
  have p := ((num V 2).mul e).add (num _ (if b then 1 else 0))
  cases b
  · exact ((((num V 2).mul ((l.l.mul u).add l.i)).succ).mul g).add p
  · exact (((num V 2).mul ((l.r.mul u).add l.j)).mul g).add p

theorem belowCost (a : Easy R w) (c : Easy R d) (p : Easy R y) :
    Cost R (fun x => below (w x) (d x) (y x)) := by
  intro T V q h i j e l
  exact (((fixedKey a c true h e l).lt (h p)).bit).add (((fixedKey a c false h e l).lt (h p)).bit)

theorem Reads.moment (a : Reads R N) (c : Easy R w) (b : Bool) :
    Cost R (fun x => Poly.moment (N x) (w x) b) := by
  intro T V q h i j e l
  exact a h (belowCost (h c) (h a.count) (fixedKey c a.count b h e l))

end
end Twin.Poly
