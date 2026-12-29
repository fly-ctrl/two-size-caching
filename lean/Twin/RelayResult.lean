import Twin.RelayApprox

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {v : ℕ}

structure Promise (s : Spec) (P W : File) (Y : List ℕ) : Prop where
  both : P.full s ∧ W.full s ∧ W.W.Twice s
  same : synced s P W
  lp : certified s P Y
  near : ∃ h : P.line.Word s,feasible h P.C P.Z

structure Response (s : Spec) (A : Prop) (p w y : Data) : Prop where
  real : ∃ P W Y, p=P.code ∧ w=W.code ∧ y=pack Y ∧ Promise s P W Y
  path : A ↔ flow s p
  cache : ∀ b,A ↔ caching s b w
  aligned : ∀ b,A ↔ storage s b w

theorem result (s : Spec) (g : Source v) :
    Response s (∃ a,CNF.sat g a) (pathFile s g).code (cacheFile s g).code
      (pack (loadFile s g)) := by
  let F := CNF.build g
  let A := circuit s F
  let d := (A.out 0).N.num
  have u := Mist.proved g s
  have v := pair s F
  have h := cap s (2*mass g)
  have e := encoded_full s (Z:=budget s F) d A.valid v h
  have r := record d e A.valid.input_twice
  have t := u.2.2.2.2.2.2
  refine ⟨⟨pathFile s g,cacheFile s g,loadFile s g,rfl,rfl,rfl,?_⟩,
    t.1.trans (path_iff s g).symm,fun b => (t.2 b).1.trans (r b).1,
    fun b => (t.2 b).2.trans (r b).2⟩
  refine ⟨⟨info s (Z:=target s F) d v h,e,Wire.twice A.valid.input_twice d⟩,
    (sheets s g).1,(sheets s g).2,?_⟩
  have l := listed d A.path (capacity s (2*mass g)) (target s F)
  have y := u.2.2.2.2.1
  obtain ⟨p,f,c,b⟩ := y
  exact ⟨l.word A.valid,push_locations l ⟨p,f,by rw [one_mul] at c; exact c,b⟩⟩

end
end Twin.Relay
