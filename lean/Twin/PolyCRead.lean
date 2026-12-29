import Twin.PolyCBranches

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {f : Fun}
def probe (source : Bool) (k : ℕ) := if source then Test.guess k else Test.bit k
def read (source : Bool) (x : Input) (i : ℕ) :=
  if source then x.guess i else peek x.data i
theorem testing (source : Bool) (x : Input) (s : Store) (k i : ℕ) :
    (probe source k).eval x (s.set k i)=read source x i := by
  cases source <;> simp [probe,Test.eval,read]

theorem Impl.read (a : Impl f) (source : Bool) :
    Impl (fun x y => (Counter.read source x (f x y)).toNat) := by
  intro k r h
  obtain ⟨d,p,z⟩ := a k r h
  refine ⟨.seq d (.branch (probe source k) (.seq (clear k) (.act (.up k))) (clear k)),
    p* .fixed 3+ .fixed 5,?_⟩
  intro x s m e w
  obtain ⟨n,i⟩ := z x s m e w
  have y := restore x (e _ le_rfl) (f x (fetch r s))
  dsimp only [Bound.add_eq,Bound.mul_eq,Bound.eval]
  cases l : Counter.read source x (f x (fetch r s)) with
  | true =>
    have u : Exec x (.act (.up k)) s (s.set k 1) 1 := by
      have g := Exec.act (x:=x) (.up k) s
      rw [Act.tick,e k le_rfl] at g
      exact g
    refine ⟨show 1≤_ by omega,(i.seq (Exec.yes ?_ (y.seq u))).mono (by omega)⟩
    rw [testing,l]
  | false =>
    refine ⟨Nat.zero_le _,?_⟩
    rw [show false.toNat=0 by rfl,Store.same (e k le_rfl)]
    refine (i.seq (Exec.no ?_ y)).mono (by omega)
    rw [testing,l]

end Counter

end
end Twin.Poly

