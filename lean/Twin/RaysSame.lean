import Twin.RaysCompare

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I J K L : Type} {P : Line I} {Q : Line J} {A : Line K} {B : Line L}

structure Same (P : Line I) (Q : Line J) where
  f : I ≃ J
  times : ∀ i b,P.atTime (i,b)=Q.atTime (f i,b)
  size : ∀ i,P.size i=Q.size (f i)

def Same.append [Fintype I] [Fintype J] (e : Same P Q) (a : Same A B)
    (r : u=x) (t : v=y) : Same (merge P A u v) (merge Q B x y) := by
  subst x
  subst y
  have j : Line.length I=Line.length J := by rw [Line.length,Line.length,Fintype.card_congr e.f]
  refine ⟨Equiv.sumCongr e.f a.f,?_,?_⟩
  · rintro (i|i) b
    · exact congrArg (earlier u v) (e.times i b)
    exact congrArg₂ (fun n x => laterAt n u v x) j (a.times i b)
  rintro (i|i)
  · exact e.size i
  exact a.size i

theorem common (h : Alike s t) (F : Formula v) :
    Nonempty (Same (body s F).path (body t F).path) ∧ Seam.split s F=Seam.split t F := by
  obtain ⟨R,q,⟨m⟩⟩ := alignedBody h F 0 0
  have w := serial m q ((body s F).good 0) ((body t F).good 0)
  refine ⟨⟨m.eqv,w,fun i => (m.job i).2.2.2.2⟩,?_⟩
  apply filtered (Equiv.prodCongr m.eqv (Equiv.refl Bool))
  rintro ⟨i,b⟩
  change (feed s F).tag (i,b)≤9 ↔ (feed t F).tag (m.eqv i,b)≤9
  rw [← Pier.Views.position,← Pier.Views.position]
  cases b
  · rw [show (feed s F).raw.atTime (i,false)=(body s F).path.l i by rfl,
        show (feed t F).raw.atTime (m.eqv i,false)=(body t F).path.l (m.eqv i) by rfl]
    change _<Seam.split s F ↔ _<Seam.split t F
    rw [before,before]
    have k := q.steps (m.job i).1 q.start
    have j := (m.job i).2.2.1
    unfold unitNet
    omega
  exact iff_of_false (Seam.later i).not_gt (Seam.later (m.eqv i)).not_gt

end Axis

end

end Twin.Rays
