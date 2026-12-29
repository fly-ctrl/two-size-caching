import Twin.PledgeTravel

namespace Twin.Pledge
open Finset Capsule Row
section

open Line Poly
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J} {p : I ≃ J}
    {s : Spec} {Z C : ℕ} {w : L.Word s} {q : I → Bool} {d : I → ℕ}

theorem use_input {A : Input J} (w : L.Word s) (a : w.input.Same A p)
    (g : executes w C q d) :
    let x := fun t j => L.retain q t (p.symm j)
    A.cost s x=w.input.cost s (L.retain q) ∧
      ∀ b,A.Run b C x ∧ A.Places b x C (d ∘ p.symm) := by
  let x := fun t j => L.retain q t (p.symm j)
  have v (t : ℕ) (i : I) : x t (p i)=L.retain q t i := by simp [x]
  have r (b : Bool) : A.cost s x=w.input.cost s (L.retain q) ∧
      A.Run b C x ∧ A.Places b x C (d ∘ p.symm) := by
    obtain ⟨y,m,h,l⟩ := a.lift_bill s (g b).1
    have e : y=x := by
      funext t j
      obtain ⟨i,rfl⟩ := p.surjective j
      exact (l t i).trans (v _ _).symm
    subst y
    exact ⟨h,m,Relay.positions a (g b).2 v⟩
  exact ⟨(r false).1,fun b => (r b).2⟩

def realized (s : Spec) (P W : File) (t : List ℕ) :=
  let u := @kept P.n t
  let f := @home P.n t
  t.length=P.n ∧ P.line.value s u+s.ca=P.Z ∧ P.line.Fits u P.C ∧
    P.line.Fixed u P.C f ∧ ∃ (h : P.n=W.n) (k : W.W.Ok),
      let x := fun z j => P.line.retain u z ((finCongr h).symm j)
      let a := W.W.input k
      a.cost s x=W.Z+s.ca ∧ ∀ b,a.Run b W.C x ∧ a.Places b x W.C (home t)

theorem decoded {P W : File} {t : List ℕ} (e : t.length=P.n)
    (g : Relay.synced s P W) (m : P.line.Word s) (y : P.Z≤P.line.allFees s)
    (z : P.line.value s (kept t)+s.ca=P.Z) (v : executes m P.C (kept t) (home t)) :
    realized s P W t := by
  obtain ⟨_,c,f,_,h,w,k,l⟩ := g
  have u := stable v
  refine ⟨e,z,u.1,u.2,h,k,?_⟩
  have r := use_input w l v
  rw [at_cost v y z] at r
  rw [c,f]
  exact r

end
end Twin.Pledge

