import Twin.SeamHybrid

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Twin.Mist

variable {s : Spec} {n u w t z C : ℕ} {A B : Capsule.Board}
    {x : Vector A.N} {y : Vector B.N} {V H U : Row (n+3)}

theorem attach (p : Tile A x C t u n V V .either) (q : Tile B y C u z n H U .frozen)
    (l : A.N.Good s w t u) (r : B.N.Good s w u z)
    (tu : t<u) (uz : u<z) (m : 2≤n)
    (pin : rigid A.N x t u 2 .either) (g : below V H) (a : ∀ i,i≤2 → pre V i=pre H i) :
    Tile (A.plus B) (Sum.elim x y) C t z n V U .frozen := by
  have j (i) : incoming B.N y u i≤outgoing A.N x u i := by
    rw [p.line.2.2]
    exact (q.line.1 i).trans (by exact_mod_cast g i)
  let h : Vector (A.N.plus B.N) := Sum.elim x y
  refine ⟨p.box.add q.box,Saturated.join l r p.full q.full j,?_,?_⟩
  · change rows _ h _ _ _ _ _
    simp only [rows,begin_sum r tu,end_sum l uz]
    exact ⟨p.line.1,p.line.2.1,q.line.2.2⟩
  change rigid _ h _ _ _ _
  intro f d
  obtain ⟨dx,dy,v⟩ := Delta.split l r tu uz d
  have b : f ∘ Sum.inr=0 := q.proof _ dy
  have e : f ∘ Sum.inl=0 := by
    apply pin _ dx
    right
    intro i w
    have eq : incoming B.N y u i=outgoing A.N x u i := by
      rw [p.line.2.2,q.line.2.1 i (w.trans m),a i w]
    rw [← v i eq,b]
    simp [incoming]
  change f=0
  funext i
  rcases i with i|i
  · exact congrFun e i
  exact congrFun b i

theorem special (s : Spec) (v : ℕ) (t) :
    let B := Plain.set s false false (raised v) t
    rigid B.net (allot B (hybrid s v)) t (t+s.time (each s false)) 2 .either := by
  intro B f g d
  have a : pin B (hybrid s v) f := fun i j => g.fixed ⟨i,j⟩
  apply a.close (k:=2) (fixed_tail s v)
  intro r e
  rcases d with x|x
  · have m := starts B f t r
    have eq : incoming B.net f t r=measure B f r := by
      rw [m,Mist.measure]
      simp [B,Plain.set,move,Nat.succ_le_iff]
    exact eq.symm.trans (x r e)
  exact (Slab.exit _ r).symm.trans (x r e)

end
end Twin.Seam
