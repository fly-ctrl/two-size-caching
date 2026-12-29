import Twin.MistMid

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

open Pier
variable {A : Capsule.Board} {s : Spec} {w T C : ℕ} {x : Vector A.N}
    (h : A.N.Good s w 0 T)
variable {n : ℕ} {V U : Row (n+3)} {Z : ℕ}

theorem vertex_under {I : Type} [Fintype I] {L : Line I} {f : I → ℝ} (a : L.Word s)
    (p : L.forcedLP C f) (q : L.opt s (L.LP C) Z f) :
    L.opt s (L.forcedLP C) Z f :=
  ⟨⟨p,fun g k b c m => q.1.2 g k (relax a b) (relax a c) m⟩,q.2.1,
    fun g b => q.2.2 g (relax a b)⟩

include h in
theorem optimum (q : s.scale*Z=T*C) (p : Tile A x C 0 T n V U .frozen) :
    let L := (A.print s w).raw
    L.opt s (L.LP C) Z x ∧ L.opt s (L.forcedLP C) Z x := by
  have r := legal h p.box p.full
  have k := Capsule.Board.word h
  suffices opt : (A.print s w).raw.opt s ((A.print s w).raw.LP C) Z x from
    ⟨opt,vertex_under k r opt⟩
  refine ⟨⟨relax k r,?_⟩,value h q p.full,fun _ a => h.lp_upper q (read h a)⟩
  intro y z b c m
  have e : y-x=0 := p.proof _ (direction h (read h b) (read h c) m p.full)
  exact sub_eq_zero.mp e

end
end Twin.Mist

