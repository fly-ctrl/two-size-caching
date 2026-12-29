import Twin.AmountArray

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {N M : Net} {p q : N.Pick} {r u' : M.Pick}
open Capsule.CNF
variable {k : Kit s} {r' : ℕ}

theorem another (k : Kit s) {q : k.A.work.Pick} (e : 4*k.n+5≤Kit.demand r')
    (f : alternate s k.A.work k.T k.A.red q d) :
    ∃ u, Low (k.origin r') u (capacity s (2*r')) (row (k.net r') k.T) (2*s.L) ∧
      (k.origin r').value s u+d=(k.origin r').value s (k.red r') := by
  obtain ⟨w,g⟩ := lengths s k.n (Kit.demand r') e
  let B : Gap.Pair := ⟨k.A.work,k.A.red,q⟩
  let x := smallJobs s B k.T (left k.n*s.m)
  let y := bigJobs s B k.T (right k.n (Kit.demand r')*s.h)
  let u := selectAll q s k.i k.j x y
  refine ⟨keep s k.T u,?_,?_⟩
  · have z : volume s ((left k.n+right k.n (Kit.demand r'))*s.L) k.n+s.L =
        capacity s (2*r') := g
    rw [← z]
    exact full_service f.ok w.low.2 w.align (boardBlue (A:=B) f w k.early)
  have b := scheme_gain (i:=k.i) (j:=k.j) (x:=x) (y:=y) (p:=k.A.red) (q:=q) (N:=k.A.work)
    (s:=s) f.charge.symm
  exact keep_gain b

theorem basic (f : universal k) (G : Source v) (a : d∈list s) :
    plan (k.line G) s (k.cap G) (k.value G) d := by
  obtain ⟨q,b⟩ := f d a
  obtain ⟨y,l,z⟩ := another k (k.enough G) (q:=q) b
  obtain ⟨x,g⟩ := Key.easy (Key.pad G k.n)
  exact (k.core _ (k.enough G)).1.stick g (first_limit _ x (Key.frontier _)).1 l z

end
end Twin.Amount
