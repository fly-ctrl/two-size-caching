import Twin.RelayTables

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {d : ℕ} {L : Check D d}

theorem flag_value (a : Easy R n) {i : ∀ x,Fin (m x)} {j : ∀ x,Fin (n x+1)}
    (b : Easy R (fun x => (i x).val)) (c : Easy R (fun x => (j x).val)) :
    Easy R (fun x => (flagAt (i x) (j x)).val) :=
  (a.add (b.mul a.succ)).add c

theorem slots_value (u : Uniform R L) :
    Easy R (fun x => slots (L.rows x+1) (L.nodes x)) :=
  u.nodes.add (u.rows.succ.mul u.nodes.succ)

theorem init (u : Uniform R L) :
    Table R (fun x => List.ofFn (enter (r:=L.rows x+1) (L.nodes x))) := by
  apply tabulate u.rows.succ
  intro T V q a i b j
  exact typed (flag_value (a u.nodes) (i:=i) (j:=fun _ => 0) b (num _ 0)) true

theorem stop (u : Uniform R L) :
    Table R (fun x => List.ofFn (leave (r:=L.rows x+1) (L.nodes x))) := by
  apply tabulate u.rows.succ
  intro T V q a i b j
  exact typed (flag_value (a u.nodes) (i:=i) (j:=fun x => Fin.last _) b (a u.nodes)) false

theorem signals (u : Uniform R L) :
    Table R (fun x => rectangle (relay (L.bucket x))) := by
  apply box u.rows.succ u.nodes
  intro T V q a i j b c
  have h := flag_value (a u.nodes) (i:=i) (j:=fun x => (j x).castSucc) b c
  apply triple (typed h false)
    (typed (flag_value (a u.nodes) (i:=i) (j:=fun x => (j x).succ) b c.succ) true)
  have y : Fast V (fun x => L.bucket (q x) (j x)=i x) :=
    ((u.color a c).eq b).congr fun _ => by rw [Fin.ext_iff];rfl
  apply (y.ite ((num _ 2).mul c) (typed h false)).congr
  intro x
  by_cases e : L.bucket (q x) (j x)=i x <;> simp [code,pair,node,e]

theorem pair_ready (u : Uniform R L) (a : View R S p)
    {i j : ∀ x, Fin (L.nodes (p x))} (b : Easy S (fun x => (i x).val))
    (c : Easy S (fun x => (j x).val)) :
    Fast S (fun x => L.pair (p x) (i x) (j x)) := by
  have v := (u.color a b).ne (u.color a c)
  exact (v.and ((u.valid a b).and ((u.valid a c).and
    (b.zero.not.imp (c.zero.not.imp (u.agrees a b c)))))).congr fun _ => by
      simp only [Check.pair,ne_eq,Fin.ext_iff,Check.bucket]

theorem conflicts (u : Uniform R L) :
    Table R (fun x => rectangle (compare (L.pair x) (L.rows x+1))) := by
  classical
  apply box u.nodes u.nodes
  intro T V q a i j b c
  have h : Fast V (fun x => i x=j x) := (b.eq c).congr fun _ => Fin.ext_iff.symm
  apply triple
  · exact typed b false
  · exact typed c false
  exact encode b ((h.or (pair_ready u a (i:=i) (j:=j) b c)).congr
    fun _ => decide_eq_true_iff.symm)

theorem uniform (u : Uniform R L) : Table R (rows L) :=
  (((init u).app (stop u)).app (signals u)).app (conflicts u)

end
end Twin.Relay
